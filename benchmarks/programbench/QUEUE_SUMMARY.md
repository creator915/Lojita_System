# ProgramBench Lean 4 / Lojita Tiered Execution Queue

- Total real instances: **200** (excluding `testorg__calculator.abc1234`)
- Locally cached Docker images: **30**

| Tier | Lean 4 Friction Category | Tasks | Cached | Active Tests | Slot Weight |
| :--- | :--- | ---: | ---: | ---: | :---: |
| Tier 0 | Smoke Calibration (ultra-clean CLI) | 3 | 1 | 2170 | 1 |
| Tier 1 | Lean 4 Friendly (text/structured/FS CLI) | 32 | 1 | 29302 | 1 |
| Tier 2 | OS / Network / Subprocess Orchestration | 48 | 10 | 51334 | 2 |
| Tier 3 | Heavy Libs / TUI / Codecs / Language Frontends (incl. easy traps) | 93 | 16 | 142871 | 2 |
| Tier 4 | Giant Systems (DB / Compiler / Media / Office) | 24 | 2 | 87612 | 4 |

### Tier 0 (first 3 of 3)
- `cmatsuoka__figlet.202a0a8` (orig=easy, lang=c, tests=1044, tags=pure_cli, docker=CACHED)
- `miserlou__loop.209927c` (orig=easy, lang=rs, tests=778, tags=pure_cli)
- `wfxr__csview.8ac4de0` (orig=easy, lang=rs, tests=348, tags=pure_cli)

### Tier 1 (first 15 of 32)
- `tomnomnom__gron.88a6234` (orig=unset, lang=go, tests=233, tags=pure_cli, docker=CACHED)
- `psampaz__go-mod-outdated.bb79367` (orig=easy, lang=go, tests=342, tags=pure_cli)
- `wfxr__code-minimap.0ddeea5` (orig=easy, lang=rs, tests=370, tags=pure_cli)
- `ecumene__rust-sloth.051c559` (orig=medium, lang=rs, tests=455, tags=pure_cli)
- `wgunderwood__tex-fmt.3f1aef6` (orig=medium, lang=rs, tests=495, tags=pure_cli)
- `mfridman__tparse.2416b4b` (orig=medium, lang=go, tests=556, tags=pure_cli)
- `drew-alleman__datasurgeon.d257cee` (orig=easy, lang=rs, tests=564, tags=pure_cli)
- `rbakbashev__elfcat.52f8cc7` (orig=easy, lang=rs, tests=646, tags=pure_cli)
- `altdesktop__i3-style.f93821b` (orig=medium, lang=rs, tests=750, tags=pure_cli)
- `clog-tool__clog-cli.7066cba` (orig=easy, lang=rs, tests=778, tags=pure_cli)
- `mookid__diffr.2152742` (orig=medium, lang=rs, tests=782, tags=pure_cli)
- `bensadeh__tailspin.6278437` (orig=medium, lang=rs, tests=785, tags=pure_cli)
- `kyoh86__richgo.313114f` (orig=medium, lang=go, tests=787, tags=pure_cli)
- `sclevine__yj.8016400` (orig=easy, lang=go, tests=825, tags=pure_cli)
- `shashwatah__jot.a92aad8` (orig=medium, lang=rs, tests=846, tags=pure_cli)

### Tier 2 (first 10 of 48)
- `sharkdp__hyperfine.327d5f4` (orig=unset, lang=rs, tests=298, tags=os_net)
- `cheat__cheat.b8098dc` (orig=unset, lang=go, tests=307, tags=os_net)
- `yaa110__nomino.f892499` (orig=medium, lang=rs, tests=338, tags=os_net)
- `pls-rs__pls.4e1ae50` (orig=medium, lang=rs, tests=354, tags=os_net)
- `simeg__eureka.df3796c` (orig=medium, lang=rs, tests=400, tags=os_net)
- `sheepla__pingu.926d475` (orig=easy, lang=go, tests=419, tags=os_net, docker=CACHED)
- `raviqqe__muffet.a882908` (orig=medium, lang=go, tests=432, tags=os_net)
- `lh3__seqtk.94e7070` (orig=unset, lang=c, tests=440, tags=pure_cli)
- `svenstaro__miniserve.8449e8b` (orig=medium, lang=rs, tests=440, tags=os_net)
- `ekzhang__bore.8e059cd` (orig=medium, lang=rs, tests=452, tags=os_net)

### Tier 3 (first 10 of 93)
- `svenstaro__genact.16f96e3` (orig=unset, lang=rs, tests=237, tags=lang_parser)
- `ys-l__flamelens.0b4dc33` (orig=medium, lang=rs, tests=311, tags=tui)
- `xorg62__tty-clock.f2f847c` (orig=easy, lang=c, tests=319, tags=tui, docker=CACHED)
- `wintermute-cell__ngrrram.8ea13c3` (orig=easy, lang=rs, tests=332, tags=tui)
- `halitechallenge__halite.822cfb6` (orig=medium, lang=cpp, tests=391, tags=lang_parser)
- `trasta298__keifu.3331426` (orig=medium, lang=rs, tests=413, tags=tui)
- `hooklift__gowsdl.2a06cec` (orig=medium, lang=go, tests=419, tags=lang_parser)
- `mibk__dupl.1bf052b` (orig=easy, lang=go, tests=450, tags=lang_parser, docker=CACHED)
- `eliukblau__pixterm.1a93fd5` (orig=easy, lang=go, tests=458, tags=codec_media)
- `ivanceras__svgbob.6d00ad9` (orig=unset, lang=rs, tests=474, tags=codec_media)

### Tier 4 (first 10 of 24)
- `doxygen__doxygen.966d98e` (orig=hard, lang=c, tests=252, tags=monolith)
- `facebookresearch__fasttext.1142dc4` (orig=unset, lang=cpp, tests=352, tags=monolith)
- `quinn-rs__quinn.bb359cc` (orig=hard, lang=rs, tests=620, tags=monolith)
- `cordx56__rustowl.655bc5c` (orig=medium, lang=rs, tests=763, tags=monolith)
- `mkj__dropbear.75f699b` (orig=medium, lang=c, tests=1075, tags=monolith)
- `ip7z__7zip.839151e` (orig=unset, lang=cpp, tests=1085, tags=monolith)
- `arq5x__bedtools2.dd57059` (orig=unset, lang=c, tests=1093, tags=monolith)
- `osgeo__gdal.0847f12` (orig=unset, lang=cpp, tests=1319, tags=monolith, docker=CACHED)
- `gromacs__gromacs.665ea4c` (orig=unset, lang=cpp, tests=1382, tags=monolith)
- `ariga__atlas.6d81150` (orig=hard, lang=go, tests=1732, tags=monolith)

