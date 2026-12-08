# The PQSB explorer

The explorer finds every Practical Quantum Safe Bitcoin transaction on Bitcoin mainnet, checks it, and shows it on a
static web page. It has three pieces:

```
bitcoind  ──blocks──▶  scanner  ──writes──▶  index (JSON)  ◀──reads──  explorer page
(private)              (verifies)                                     (static, public)
```

1. **Bitcoin Core node (mainnet).** The source of chain data by default. Its RPC stays on localhost and is never
   exposed. Without a node, the scanner can read blocks from public Esplora APIs instead and check them itself
   ([section 1b](#1b-without-a-node-public-esplora-apis)).
2. **Scanner**, `python3 -m qsb2 scan` (`qsb2/scan.py`, with the RPC client `qsb2/rpc.py`, or `qsb2/esplora.py` for
   the APIs). It reads blocks, finds PQSB transactions, verifies them, and writes `explorer/index.json`. Standard
   library only, like the rest of this repository. With a node it calls no service but your own node.
3. **Explorer page**, `explorer/index.html`. One static file with no build step and no external scripts. It reads only
   `index.json` from its own folder and never talks to the node. Transaction and block links go to mempool.space.

## 1. The node

### Version and disk

* **Bitcoin Core 28 or later.** The scanner uses `getblock HASH 3`, which gives each transaction's hex and the output
  each input spends; verbosity 3 needs 26 or later. Download from <https://bitcoincore.org/en/download/> and check the
  release's `SHA256SUMS` and its signatures, as the download page describes.
* **Disk.** About 700 GB for the full chain (blocks and undo data) plus about 12 GB for the chainstate, as of the end of
  2026; an SSD makes the first sync much faster. With pruning (below), about 20 GB of blocks plus the chainstate.
* **First sync.** From about a day on a fast machine with an SSD and a large `dbcache` to a week or more on a small
  one. `dbcache=4000` (MB) or more during the first sync helps a lot; lower it afterwards if memory is tight.

### `bitcoin.conf`

The file lives in the data directory: `~/.bitcoin/bitcoin.conf` on Linux, `~/Library/Application Support/Bitcoin/bitcoin.conf`
on macOS.

```ini
# The scanner talks to this node over RPC, on this machine only.
server=1
rpcbind=127.0.0.1
rpcallowip=127.0.0.1
# Cookie authentication: no rpcuser and no rpcpassword in any file. bitcoind writes .cookie in the data directory
# on each start. If the scanner runs as another user, let the group read the cookie (Bitcoin Core 28 and later):
#rpccookieperms=group

# No txindex: getblock with verbosity 3 reads each input's prevout from the undo data.
txindex=0

# Disk: keep every block if you have about 700 GB. Otherwise prune, and read "Pruning" below first.
prune=0
#prune=20000

# Only while the first sync runs: more memory for the UTXO cache.
dbcache=4000

# Optional. The scanner polls getbestblockhash (every 10 s by default), which is enough; ZMQ is there for other tools.
#zmqpubhashblock=tcp://127.0.0.1:28332
```

### Pruning

With `prune=20000` the node keeps about the last 20 GB of blocks, a little over two months of them. The scanner needs
every block from **978,243** (the first SegWit PQSB funding) to the tip, and for each spend it also reads the funding's
block. So with pruning:

* **Run the first scan before pruning passes block 978,243.** Once the node has pruned a block, the scan cannot read it
  and stops with a message saying so; then only a node with that block (an unpruned one, or a pruned one resynced) can
  fill the gap.
* After the first scan, keep the scanner running (`--follow`, below): it reads each block as it arrives, long before
  pruning reaches it.
* `getblockchaininfo` shows `pruneheight`, the lowest block the node still has. The scanner refuses to start below it.

### A faster first sync: assumeutxo

Bitcoin Core 28 can start from a snapshot of the UTXO set at block 840,000 (`loadtxoutset`, "assumeutxo"). The node is
usable at the tip within hours, and checks the blocks before the snapshot in the background afterwards. Bitcoin Core
does not ship the snapshot file: any node can write one with `dumptxoutset`, and the node accepts a file only if its
hash equals the one built into that release, so the source of the file matters less than the release you trust. Bitcoin
Core's `doc/assumeutxo.md`, in the release's source, has the current instructions. In short:

```sh
bitcoind -daemon                                  # let it sync headers past block 840,000 first
bitcoin-cli -rpcclienttimeout=0 loadtxoutset /path/to/utxo-840000.dat
bitcoin-cli getchainstates                        # the snapshot chainstate, then the background one
```

Blocks after the snapshot are downloaded and validated as usual, with their undo data, so the scanner works as soon as
the node reaches the tip; the scan's blocks, from 978,243, are all after the snapshot.

### Running the node as a service

**Linux (systemd).** `/etc/systemd/system/bitcoind.service`, for a user `bitcoin` whose data directory is
`/var/lib/bitcoind`:

```ini
[Unit]
Description=Bitcoin Core
After=network-online.target
Wants=network-online.target

[Service]
User=bitcoin
Group=bitcoin
ExecStart=/usr/local/bin/bitcoind -datadir=/var/lib/bitcoind -conf=/var/lib/bitcoind/bitcoin.conf
Restart=on-failure
TimeoutStopSec=600

[Install]
WantedBy=multi-user.target
```

`sudo systemctl enable --now bitcoind`, then `journalctl -u bitcoind -f` and `bitcoin-cli -datadir=/var/lib/bitcoind getblockchaininfo`.

**macOS (launchd).** `~/Library/LaunchAgents/org.bitcoin.bitcoind.plist`:

```xml
<?xml version="1.0" encoding="UTF-8"?>
<!DOCTYPE plist PUBLIC "-//Apple//DTD PLIST 1.0//EN" "http://www.apple.com/DTDs/PropertyList-1.0.dtd">
<plist version="1.0"><dict>
  <key>Label</key><string>org.bitcoin.bitcoind</string>
  <key>ProgramArguments</key><array><string>/usr/local/bin/bitcoind</string></array>
  <key>RunAtLoad</key><true/>
  <key>KeepAlive</key><true/>
  <key>StandardErrorPath</key><string>/tmp/bitcoind.err</string>
</dict></plist>
```

`launchctl load ~/Library/LaunchAgents/org.bitcoin.bitcoind.plist`. Without `-datadir` it uses the default data
directory above.

### Security

* The RPC is bound to 127.0.0.1 and accepts only 127.0.0.1. Do not forward port 8332, and do not open it in a firewall.
* The scanner reads the cookie file each time the node asks for it, and never prints, logs or stores it.
* The machine that serves the page gets only the JSON index and the page, never RPC access. If the node and the web
  server are on different machines, push `index.json` to the web server (below), rather than letting the web server
  reach the node.

## 1b. Without a node: public Esplora APIs

`--source esplora` reads the blocks from public Esplora APIs, by default
[mempool.space](https://mempool.space/docs/api/rest) and [blockstream.info](https://github.com/Blockstream/esplora/blob/master/API.md),
in place of a node: no first sync, no 700 GB download, a machine of 1 vCPU, 1 GB of memory and a few GB of disk. The
scanner does not take their word for anything it can check (`qsb2/esplora.py`):

| what | how it is checked |
|---|---|
| the chain | every source must give the same hash for the tip (the lowest tip among them); while they differ the scan waits and retries, and stops if they keep differing (2 minutes). The hashes below it follow each checked header's previous hash down from that tip: a block hash commits to every block before it, so the sources agree on those too, and the other sources get one request a pass rather than one a block |
| a block | read raw from the first source (the others if it fails): its header hashes to that hash and meets the proof of work of its own `bits` (on mainnet at least 2^70 hashes, about 500 times below today's difficulty); its transactions hash to the merkle root, with no repeats; its witnesses hash to the coinbase's witness commitment; its height is the coinbase's (BIP 34) |
| a spent output | read from the raw transaction that made it, which must hash to its txid; its block height must be the same at every source, and the scanner then reads that block, checked as above |

So a source cannot change, add or hide a transaction inside a block it serves, or change a witness or a spent output.
A source is not followed to another address (no redirects), its answers are read up to a size (a raw block: 4.2 MB)
and a time (5 minutes for one answer), and an answer that is no answer is a pass to try again. A source that is behind
the others holds the scan back, but nothing already in the index is dropped until a stored block is contradicted.
What is left to trust is that the chain the sources agree on is Bitcoin's best valid chain: two operators would have to
show the same other chain, with real proof of work on each block. A node of your own checks that too.

Differences from a node:

* **Blocks only.** `--mempool` needs a node.
* **A Legacy spend** is found by its scriptSig, 500 bytes or more (1,665 at level 124; rare in ordinary blocks), or by
  spending a lock the index lists; only such inputs have their spent output read. A SegWit spend is found by its
  witness, as with a node.
* **The load** is on the APIs: per block, a header and one raw block of 1.5 to 2 MB from the first source, and per
  pass the tip from each source, with at least 0.5 s between requests to one source; a PQSB transaction adds a few small requests. The first scan, of
  about 400 blocks at the end of 2026, takes 10 to 20 minutes; afterwards about 300 MB a day. A source that answers
  HTTP 429 (too many requests) is waited for and retried, and the log says so once.
* `--esplora-url URL`, repeated, sets the sources (the first serves the blocks). One source alone works, with a
  warning: nothing then confirms its chain.

```sh
python3 -m qsb2 scan --source esplora                          # from 978,243 to the tip
python3 -m qsb2 scan --source esplora --follow --interval 60   # then keep it running (as a service: below)
```

## 2. The scanner

### Building and first run

```sh
cd pqai-btc-everything/implementation-app
(cd verifier && cargo build --release)    # Bitcoin Core's consensus library, for the consensus check of every spend
python3 -m qsb2 scan                       # from 978,243 to the tip on mainnet; writes explorer/index.json
```

Without `verifier/` built, the scanner still runs and records the consensus check as `null`. The solver is not needed.

| flag | what it does |
|---|---|
| `--from H` | first block. A new index starts at 978,243 on mainnet (0 on other chains). Lower than the stored tip: rescans from `H`, and the index comes out the same as before |
| `--index PATH` | the index to write; default `explorer/index.json` |
| `--follow` | keep running: poll the node every `--interval` seconds and process each new block. A node or source that does not answer is retried after `--interval` (at least 30 s) |
| `--interval S` | seconds between polls with `--follow` (default 10). A block comes about every 10 minutes, so 60 is plenty and lighter on the node or the APIs |
| `--mempool` | also list unconfirmed SegWit PQSB spends (the mempool is read in batches; the first pass on a full mainnet mempool takes a minute or two). Needs a node |
| `--source node\|esplora` | where blocks come from: your node over RPC (default), or public Esplora APIs ([1b](#1b-without-a-node-public-esplora-apis)) |
| `--esplora-url URL` | an Esplora API, repeated for each source; default mempool.space and blockstream.info |
| `--datadir DIR`, `--cookie FILE` | where the node's `.cookie` is; default the platform's data directory |
| `--rpc-url URL` | default `http://127.0.0.1:8332` (the chain's port with `--chain`) |
| `--chain main` | `main`, `test`, `testnet4`, `signet` or `regtest`: the cookie's subdirectory and the default port |

Restarting continues from the stored tip. A scan of a few thousand mainnet blocks takes minutes: each block's JSON
is parsed, and only candidates are decoded.

### What it finds

A pre-filter on each block's JSON picks the candidates:

* **a SegWit spend:** an input whose witness has 40 or more items, the last of them (the witness script) 1,500 to
  3,600 bytes;
* **a Legacy funding:** an output whose scriptPubKey is 4,000 bytes or more;
* **a Legacy spend:** an input whose prevout's scriptPubKey is 4,000 bytes or more.

Each candidate's script is classified by its shape: its opcodes, its small pushes, and the lengths of its pushes of
20 bytes or more, which identify a layout without any secret (`tests/run.py` compares the mainnet Legacy script
with a fresh lock the same way). The only part of a layout that changes with the level is the constant of each
`OP_SIZE <D> OP_EQUALVERIFY`, T's exact length at a position. The scanner masks those constants, matches the rest
against every known layout, and reads D from them, and the level from D.

| layout | mode | what it is | levels |
|---|---|---|---|
| `p2wsh-tags-422` | SegWit | the P2WSH lock with tags over groups: 8 positions, 113 commitments, schedule `AllBlCllllf`, joins 422, cap 1 (`qsb2/p2wsh_tags.py`) | 64, 72, 80, 88 |
| `p2wsh-tags-224` | SegWit | the same lock: 8 positions, 113 commitments, schedule `AlBllCllllf`, joins 224, cap 2 | 79, 87, 95 |
| `p2wsh-tags-424` | SegWit | the same lock: 9 positions, 82 commitments, schedule `AllBlClllllf`, joins 424, cap 4 | 77, 85, 93 |
| `p2wsh-pins` | SegWit | the earlier P2WSH lock, with pins: 9 positions, 79 commitments, 4 pins (`qsb2/p2wsh_pins.py`) | 64, 72, 80, 88; 96 of earlier releases |
| `p2wsh-pins-88` | SegWit | the earlier lock with pins: 8 positions, 88 commitments, 6 pins | 79, 87, 95 |
| `p2wsh-pins-99` | SegWit | the earlier lock with pins: 8 positions, 99 commitments, 5 pins | 77, 85, 93 |
| `p2wsh-nopins-90`, `p2wsh-nopins-121` | SegWit | the P2WSH lock without pins: 10 positions and 90 commitments, or 9 and 121 (`../implementation-main/qsb2/p2wsh.py`) | 64 to 92 |
| `p2wsh-first` | SegWit | the first version: 10 positions, 88 commitments, a clamp on the last index | 80 |
| `legacy-four-206`, `-222`, `-230` | Legacy | Legacy PQSB, four components (`qsb2/legacy_four.py`) | 92 to 124; 132; 140 |
| `legacy-four-157-paper`, `-110-paper`, `-220-paper` | Legacy | three settings of the paper: lists of 157 and 110 (D = 56), and of 220 with openings 3, 4, 5 | 124, 124, 132 |
| `unknown` | either | 20 or more 20-byte pushes followed by OP_CODESEPARATOR and signature-check blocks, matching no layout | none |

A known layout with lengths that are in no table (a test setting such as `--D 58`) is listed under its layout with
level `null` and its D. `unknown` is there so that other people's variants show up; the page lists them with the
checks that could run.

Anyone can have any script mined, so the scanner takes nothing it reads for granted:

* A SegWit candidate counts only if the spent output is the P2WSH of the witness's last item: for any other output
  (a later witness version, a Taproot control block) that item never ran as a script.
* A length test `OP_SIZE <D> OP_EQUALVERIFY` counts as T's length only for D from 1 to 73, the longest a signature can
  be; any other constant makes the script one of no known layout. A script of no known layout records 16 length tests
  at most.
* A candidate that the code was not written for is logged as skipped, and the scan goes on: no transaction can stop
  it at its block. The index is strict JSON (no `Infinity` or `NaN`), which a browser could not read.

### What it checks on a spend

Each check is recorded as `true`, `false`, or `null` where it could not run:

| check | what |
|---|---|
| `model` | the model of the script (`qsb2/model.py`) accepts: the witness for SegWit (BIP 143 digests), the scriptSig's stack for Legacy |
| `consensus` | Bitcoin Core's consensus library accepts the input against the spent output (`check.consensus_output`); `null` without `verifier/` |
| `script_hash` | SegWit: SHA256 of the witness script is the spent output's P2WSH program |
| `rebuilt` | SegWit: the script is rebuilt byte for byte from its own commitments and key by the layout's script builder |
| `relay` | SegWit: within Bitcoin Core's standard P2WSH limits (`model.p2wsh_relay_rules`) |
| `arrangements` | the lock with tags: the orders of the openings and aims of the tags that the spend leaves a forger, counted to one above the layout's cap, at least 1 and at most the cap (as `tests/tags.py`); the lock with pins: the orders of the openings left, at most the layout's cutoff, 120 with 4 pins (as `tests/pins.py`) |
| `t_lengths` | T's length at each position equals the layout's D |

A Legacy funding output gets `limits` (within 10,000 bytes and 201 operations). The details record the model's
reason, T's lengths, the witness or scriptSig size, the arrangements, and the forgery bound of the level (and, for a
spend with tags or pins, of that spend).

### The funding of a spend

* **SegWit:** a P2WSH output shows its script only when it is spent, so a SegWit lock is found by its spend. The funding
  entry is made from the spend's prevout (value, height, scriptPubKey), and its block, position, fee and size are read
  from the node by height (`getblockhash`, `getblock HASH 1`, `getrawtransaction TXID 2 BLOCKHASH`; no txindex).
  It is marked `"derived": true`.
* **Legacy:** the output holds the whole script, so the funding is found by itself and listed as **funded, unspent**
  until an input spends it; then the two are linked both ways.

### The miner

The coinbase scriptSig's printable runs (4 characters or more) are kept as the tag, and a small built-in table of pool
tags (`scan.POOLS`) gives a pool name. Nothing is looked up elsewhere.

### The index

`explorer/index.json`, written atomically (a temporary file in the same folder, then a rename):

* `entries`: one per PQSB input spent (`kind: "spend"`) and per PQSB output funded (`kind: "funding"`), ordered by
  height, then position in the block. Each has `txid`, `n` (the input or the output), `mode`, `layout`, `level`, `D`,
  `forgery_bits`, the script's size, operations and SHA256, `height`, `block_hash`, `position`, `time`, `fee`,
  `vsize`, `fee_rate`, `value`, `miner`, `checks`, `ok`, `details`, and the link: `funding` on a spend, `spent_by` on
  a funding.
* `mempool`: unconfirmed SegWit spends, with `--mempool`.
* `tip`, `recent_blocks` (the last 12 heights and hashes), `start_height`, `updated` (Unix time), `chain`, and
  `layouts` (each layout's title and description, for the page).

In practice a PQSB transaction has one PQSB input or output, so an entry is a transaction.

### Reorgs

On start and before each new block, the scanner compares its stored hashes with the node's. On a mismatch it finds
the last stored block still on the node's chain, drops every entry above it (and a SegWit funding known only by a
dropped spend), unlinks the fundings those spends had spent, and rescans from there. A reorg deeper than the 12 stored
blocks has never happened on mainnet; if it did, the scanner rescans from its lowest stored block, and
`--from` with a lower height rescans further.

### Running the scanner as a service

**Linux (systemd).** `/etc/systemd/system/pqsb-scan.service`, as the user `bitcoin` (or another user in its group,
with `rpccookieperms=group`):

```ini
[Unit]
Description=PQSB explorer scanner
After=bitcoind.service
Requires=bitcoind.service

[Service]
User=bitcoin
WorkingDirectory=/opt/PQSB/pqai-btc-everything/implementation-app
Environment=PYTHONUNBUFFERED=1
ExecStart=/usr/bin/python3 -m qsb2 scan --follow --interval 60 --datadir /var/lib/bitcoind --index /var/www/pqsb/index.json
Restart=always
RestartSec=30

[Install]
WantedBy=multi-user.target
```

Add `--mempool` to list unconfirmed spends too (more load on the node). **Without a node** (`--source esplora`), run it
as its own user, with no `bitcoind.service` lines:

```ini
[Unit]
Description=PQSB explorer scanner (Esplora sources)
After=network-online.target
Wants=network-online.target

[Service]
User=pqsb
Group=pqsb
WorkingDirectory=/opt/PQSB/pqai-btc-everything/implementation-app
Environment=PYTHONUNBUFFERED=1
ExecStart=/usr/bin/python3 -m qsb2 scan --source esplora --follow --interval 60 --index /var/www/pqsb/index.json
Restart=always
RestartSec=60
NoNewPrivileges=true
ProtectSystem=strict
ReadWritePaths=/var/www/pqsb
ProtectHome=true
PrivateTmp=true

[Install]
WantedBy=multi-user.target
```

The scanner writes the index atomically, a temporary file and then a rename in the same folder, so its user needs
write access to the folder itself, not only to the file. For the user `pqsb`, a system user with no login and no home:
`sudo adduser --system --group --no-create-home pqsb`, then `sudo install -d -o pqsb -g pqsb -m 755 /var/www/pqsb` (or
`-o bitcoin`). Run the first scan as that user too, so the service continues from its index:
`sudo -u pqsb python3 -m qsb2 scan --source esplora --index /var/www/pqsb/index.json`. `PYTHONUNBUFFERED=1` makes the
scanner's lines reach the journal as they are printed; without it Python holds them back under systemd. `sudo systemctl enable --now pqsb-scan`; `journalctl -u pqsb-scan -f` shows each block that holds a
PQSB transaction and a summary after each pass. Copy `explorer/index.html` to `/var/www/pqsb/` once (and again when it
changes).

**macOS (launchd).** `~/Library/LaunchAgents/org.pqsb.scan.plist`:

```xml
<?xml version="1.0" encoding="UTF-8"?>
<!DOCTYPE plist PUBLIC "-//Apple//DTD PLIST 1.0//EN" "http://www.apple.com/DTDs/PropertyList-1.0.dtd">
<plist version="1.0"><dict>
  <key>Label</key><string>org.pqsb.scan</string>
  <key>WorkingDirectory</key><string>/Users/YOU/PQSB/pqai-btc-everything/implementation-app</string>
  <key>ProgramArguments</key><array>
    <string>/usr/local/bin/python3</string><string>-m</string><string>qsb2</string><string>scan</string>
    <string>--follow</string><string>--mempool</string>
  </array>
  <key>RunAtLoad</key><true/>
  <key>KeepAlive</key><true/>
  <key>StandardOutPath</key><string>/tmp/pqsb-scan.log</string>
  <key>StandardErrorPath</key><string>/tmp/pqsb-scan.log</string>
</dict></plist>
```

With `--follow` the index's `updated` time is refreshed at least every 5 minutes even when no block comes, so the page
does not call a healthy scanner stale.

## 3. Publishing the page

`explorer/` holds the page; the scanner writes `index.json` beside it (`explorer/index.json` is not committed). Any
static web server will do: the page fetches `index.json` from its own folder.

* **On the same machine**, point the web server's root at the folder, or run the scanner with
  `--index /var/www/pqsb/index.json` and copy `index.html` there. Serve `index.json` compressed (it is mostly hex and
  shrinks about 3 times) with `Cache-Control: no-cache`, so browsers and other readers keep a copy but ask each time
  whether it changed (a 304 with no body when it has not), and `Access-Control-Allow-Origin: *`, so other pages can
  read it. With [Caddy](https://caddyserver.com/), which gets and renews the HTTPS certificate itself, the whole
  `/etc/caddy/Caddyfile` is:

  ```
  pqsb.example.com {
      root * /var/www/pqsb
      encode zstd gzip
      header /index.json Cache-Control "no-cache"
      header /index.json Access-Control-Allow-Origin "*"
      file_server
  }
  ```

  Point the name's DNS A (and AAAA) record at the machine and open ports 80 and 443 (80 for the certificate's
  challenge and the redirect to HTTPS). The index is then at `https://pqsb.example.com/index.json` and the page at
  `https://pqsb.example.com/`. Never open port 8332. To look at it locally:
  `python3 -m http.server -d explorer 8000` and open <http://127.0.0.1:8000/> (the page cannot read `index.json`
  from a `file://` address).
* **On another machine**, push the two files after each pass, for example a cron line or systemd timer every minute:
  `rsync -a explorer/index.html explorer/index.json web:/var/www/pqsb/`. The web server never reaches the node.
* **GitHub Pages**, from a small public repository that holds only the data (so the scanner's machine can write to
  that repository and nothing else): the machine pushes `index.json`, `index.html` and an empty `.nojekyll` as one
  commit that replaces the last, so the repository never grows a history, at most every 10 minutes (Pages builds about
  10 times an hour at most). The machine needs no web server and no open port but SSH. Pages serves the file
  compressed, with `Access-Control-Allow-Origin: *` and `Cache-Control: max-age=600` (which cannot be changed: a
  browser may show a copy up to 10 minutes old). Set up, for a repository `OWNER/REPO`:

  1. On the machine, a key for the scanner's user:
     `sudo install -d -o pqsb -g pqsb -m 700 /var/lib/pqsb-publish`, then
     `sudo -u pqsb ssh-keygen -t ed25519 -N "" -f /var/lib/pqsb-publish/deploy_key`. Add `deploy_key.pub` to the
     repository under Settings, Deploy keys, with write access (for that repository alone).
  2. GitHub's host key: `sudo -u pqsb sh -c 'ssh-keyscan -t ed25519 github.com > /var/lib/pqsb-publish/known_hosts'`,
     and check that `sudo ssh-keygen -lf /var/lib/pqsb-publish/known_hosts` shows GitHub's published fingerprint,
     `SHA256:+DiY3wvvV6TuJJhbpZisF/zLDA0zPMSvHdkr4UvCOqU` for ED25519.
  3. `/usr/local/bin/pqsb-publish` (mode 755). `HASH` must be the repository's own object format: a repository can be
     SHA-1 or SHA-256, and a push of the other format fails with "the receiving end does not support this repository's
     hash algorithm". `GIT_TRACE_PACKET=1 git ls-remote git@github.com:OWNER/REPO.git` shows it (`object-format=`).

     ```sh
     #!/bin/sh
     set -eu
     SRC=/var/www/pqsb; DIR=/var/lib/pqsb-publish; WORK=$DIR/repo; HASH=sha256
     export GIT_DEFAULT_HASH=$HASH
     export GIT_SSH_COMMAND="ssh -i $DIR/deploy_key -o IdentitiesOnly=yes -o UserKnownHostsFile=$DIR/known_hosts -o StrictHostKeyChecking=yes"
     [ -s "$SRC/index.json" ] || { echo "no index yet"; exit 0; }
     mkdir -p "$WORK"; cd "$WORK"
     cp "$SRC/index.json" index.json.new
     python3 -c 'import json,sys; json.load(open(sys.argv[1]))' index.json.new
     if [ -f index.json ] && cmp -s index.json.new index.json && [ -f .pushed ]; then rm index.json.new; echo "unchanged"; exit 0; fi
     mv index.json.new index.json; cp "$SRC/index.html" index.html; touch .nojekyll; rm -f .pushed
     TIP=$(python3 -c 'import json; print(json.load(open("index.json"))["tip"]["height"])')
     rm -rf .git; git init -q -b main --object-format=$HASH
     git add index.json index.html .nojekyll
     git -c user.name=pqsb-publish -c user.email=pqsb-publish@users.noreply.github.com commit -q -m "Index at block $TIP"
     git push -q -f git@github.com:OWNER/REPO.git main
     touch .pushed; echo "pushed: index at block $TIP"
     ```
  4. A oneshot service `pqsb-publish.service` (`User=pqsb`, `ExecStart=/usr/local/bin/pqsb-publish`, and
     `ProtectSystem=strict`, `ReadWritePaths=/var/lib/pqsb-publish`, `ProtectHome=true`, `PrivateTmp=true`,
     `NoNewPrivileges=true`) and a timer `pqsb-publish.timer` with `OnBootSec=2min` and `OnUnitActiveSec=10min`:
     `sudo systemctl start pqsb-publish` for a first push, then `sudo systemctl enable --now pqsb-publish.timer`.
  5. In the repository, Settings, Pages: deploy from the branch `main`, folder `/ (root)`. The index is then at
     `https://OWNER.github.io/REPO/index.json` and the page at `https://OWNER.github.io/REPO/`.

The page shows the blocks that hold PQSB transactions as a row, oldest to newest, a page at a time: the arrow buttons (or
the arrow keys) move between pages, **Oldest block** and **Latest block** (or Home and End) go to either end. Unconfirmed spends sit in a Mempool block
at the end. A block opens below the row
to its PQSB transactions and its own facts (hash, miner, time, value, fees); a transaction opens to its details: the transaction
(block, fee, size, witness or scriptSig), every check with its reason, the forgery bound where the layout is known, and a link to its funding or spend. A block of one transaction opens straight to it. Failed checks come first, worded as
failures with their reason. The txid and the block hash have a copy button, and links to mempool.space say so. The search bar takes a
txid, its first characters, a block height or a block hash, and `index.html#TXID` or `#HEIGHT` opens that transaction or block;
Back and Forward move between what was opened. When the index is more than an hour old the page says how long ago
it was updated; with no transactions it says "No PQSB transactions yet".

### In the builder

The builder (`tools/pqsb_app.py`, [`pqsb-app.md`](pqsb-app.md)) shows the same page in its Explorer tab. Its own local
server downloads `index.json` from `https://quantum.espressosys.com/index.json`, or the address in `PQSB_EXPLORER_INDEX`,
and writes it into the page, which then drops its own title and footer. So a published index serves both the website and
every builder that points at it, and the builders ask the same "has it changed?" question as the page does.

## 4. Tests

```sh
python3 tests/scan.py                         # without BITCOIN_BIN: the hex, a stand-in chain, and false positives
BITCOIN_BIN=/path/to/bitcoin/bin python3 tests/scan.py   # also end to end on regtest: about 10 s with the CPU solver
```

1. **The mainnet transactions** in `mainnet/` and `../implementation-main/mainnet/`, classified from their hex: the
   first version (88 commitments, the clamp) twice, level 80 without pins, level 88 with pins, Legacy 124's funding
   and spend. Every check passes, and the same spend paying one satoshi less is refused by the model and the
   consensus library. Then the lock with tags over groups, of which nothing is on mainnet: every level's script
   classifies as its layout and level, and a spend of each of its three layouts at test lengths, on a made-up
   funding, passes every check; it is refused with one satoshi less and with two tags exchanged, and a spend that
   leaves more than the cap fails the `arrangements` check.
2. **A stand-in chain** served by a stand-in for the node's RPC, with those transactions at their real heights from
   978,243: the scan finds each, with the right layout and level, links fundings and spends, reads the miner tags,
   lists a funded Legacy lock at level 132 that nobody spent, and gives no entry for a P2WPKH payment, a 2-of-3 P2WSH
   multisig spend and a 5,000-byte OP_RETURN. A restart changes nothing; `--from` below the tip gives the same index; a
   reorg moves a spend to its new block, and another drops it with the funding it alone showed.
3. **On regtest** (with `BITCOIN_BIN`): a SegWit lock with tags and one with pins at level 64's real lengths and a
   Legacy lock at `D = 58`, funded and spent on a node started by `check.Node`, then scanned over RPC by `python3 -m qsb2 scan`. The
   SegWit spend is listed with `--mempool` while unconfirmed, then at its block with every check true; the Legacy lock
   is listed under `legacy-four-206` with level `null` and D = 58; then the block with the SegWit spend is invalidated
   and replaced by an empty one, the entry goes back to the mempool list, and when mined again it returns at its new
   height.
