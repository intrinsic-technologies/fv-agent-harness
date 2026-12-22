# fv-agent-harness: A Verified Kernel and Harness for a Coding Agent

We present a small x86-64 kernel and a coding agent for an AWS `c6i.metal` bare-metal server, together with Lean proofs about the compiled binaries. The agent runs as a harness of three programs with separate rights: one talks to the model provider, one holds the task and one works on files. For any three programs the kernel loads, we prove that it sends network frames only to one destination chosen before boot, keeps each program inside its role and its memory, and keeps frames it rejects from changing anything a program can see. For every permitted configuration of the harness programs in this repository, further theorems describe the requests the agent sends, how it handles its API token, which commands it runs and which files it can change.

The Lean proofs are about machine code. They cover the exact bytes of the kernel image and of the three harness programs, run in a Lean model of x86-64 and of the server's network card and serial port. They hold for every boot the model allows, under any interrupt schedule and whatever arrives from the network. They do not cover the C source, and they rest on the [assumptions](#assumptions-and-trusted-components) listed below.

## How it works

We consider the two participants in a simple agent setup:

- The **operator** runs the agent on a server. They give it a task, a workspace (`/work`) and an API token for the provider. They want to know where the agent can send data, which programs can read the token file, whether the agent can change files outside the workspace and whether the network can steer it except through the provider.
- The **model** is reached through the provider's API and decides which commands the agent runs. Nothing here assumes that the model behaves well.

The **provider** is the HTTPS endpoint the service authenticates. It can be the OpenAI API at `api.openai.com` or a relay. The operator chooses the destination, hostname and second trust anchor before boot. The first trust anchor stays fixed.

fv-agent-harness provides the operator with two layers:

- **A kernel that separates the agent into roles.** No single program can both read the workspace and use the network. The kernel checks every frame that leaves or enters the machine against one destination, and it is the only code that touches the network card.
- **Formal verification.** Lean proofs about the compiled kernel show that these rules hold for any three programs it loads, even hostile ones. Lean proofs about the compiled harness programs show what this particular agent does with its rights.

![Three programs run on the kernel inside one AWS c6i.metal server. The service talks to the model provider through the network card, the controller holds the task, and the tools program works on files and starts child programs. Pipes connect the controller to the other two.](assets/architecture.svg)

We implement this with one kernel and a harness of three programs:

- **Kernel (`kernel-aws-metal.elf`)** runs on one processor with maskable interrupts off. It drives the AWS ENA network card and the serial console, and gives each of its 16 process slots its own memory. It keeps a file system in memory. It accepts a frame in either direction only if it is TCP between the configured local address and the configured peer address and port. The destination is 16 bytes of the kernel image, set before boot.
- **Service (`service.elf`, slot 0)** is the only program with the network right. It is an HTTPS client built on Mbed TLS 3.6.8. At startup it reads `/secret/api_token` through a dedicated kernel call. It uses the token to send each request from the controller as a POST to the provider and passes the reply back. It has no general file or fork right.
- **Controller (`core.elf`, slot 2)** holds the task and sends requests until the provider finishes, a resource limit is reached or an error occurs. It has no network, file or fork right, and reaches the other two programs only through four pipes. The [prime-counting task](agent/controller/compact/task.txt) asks the model to write and run a C program that counts the primes below 10,000. The [denial task](agent/controller/extended/task.txt) asks it to test whether the kernel denies a C program read access to `/secret/api_token` and report only the diagnostic and exit status.
- **Tools (`tools.elf`, slot 1)** has the file and fork rights and no network right. It carries out seven commands inside `/work`: `list_dir`, `read_file`, `write_file`, `stat`, `chmod`, `rename` and `run`. At startup it installs [TinyCC](agent/compiler/README.md) in the workspace. Given the path of a C file, `run` starts `/work/bin/tinycc` in a child process in one of the slots 3 to 15. The compiler links a native x86-64 program at `/work/.cc/last.elf` and, on success, replaces itself with that program. The tools collect output, diagnostics and exit status.

The guest sets no fixed turn count or overall time limit for a job. Each request includes its conversation history, so a long tool result costs space again on every subsequent request. The controller can write up to 32 MiB to its request pipe, including the five-byte header of each request. The service separately allows 32 MiB of HTTP request bodies. Both programs track up to 4,096 distinct tool call IDs and reject a batch that reuses an ID or exceeds the available space. The [service](agent/service/secure.c) still limits connection setup to 30 seconds and each exchange to 120 seconds. The kernel has a fixed send quota for each boot: [1,048,576 frames and 1 GiB of frame bytes](kernel/arch/nmi_tx_const.h#L27). Once either is used up, every further send fails with `ENOSPC`, so no more frames leave the machine. A provider may impose its own limits.

GRUB loads the kernel with the three programs and one additional module, `/boot/api_token`. That module supplies the contents of `/secret/api_token` in the in-memory filesystem. This is the only credential input. The service startup page contains just a version and the network card's MAC address, padded with zeros. The kernel prints a short boot report on the serial console before the programs start and writes nothing there afterwards.

The loader accepts exactly four modules in the order used by the [disk builder](deploy/aws.sh). The service, tools and controller occupy indices 0, 1 and 3. Index 2 supplies the token file. For a boot without a token, the disk builder supplies a single NUL byte, which the service rejects. The loader copies the file into the in-memory filesystem and clears its source before relocating the programs. The [service](agent/service/launch.c) rejects a page containing a credential and cannot use it as a fallback.

## Guarantees from formal verification

There are two sets of theorems. The kernel guarantees in [`proofs/Kernel/Statements.lean`](proofs/Kernel/Statements.lean) hold for every permitted network destination and for **any** three program files the loader accepts. A separate boot witness uses the pinned kernel image. The four harness statements in [`proofs/Harness/Statements.lean`](proofs/Harness/Statements.lean) hold for every permitted [deployment](proofs/Harness/Spec/Deployment.lean#L12). Choosing a deployment, a task and its controller layout fixes the kernel and the three harness programs byte for byte. All of them are stated in the semantics of the x86 ISA from the `x86` package pinned in [`PINS.toml`](PINS.toml), and in our own models of the platform, the network card and the serial port in [`proofs/Kernel/Spec/`](proofs/Kernel/Spec/).

The safety statements concern **covered runs**. A [`Run`](proofs/Kernel/Spec/CoveredRun/Run.lean#L20) is a boot of the kernel from its entry point with an arbitrary interrupt schedule, arbitrary incoming frames and arbitrary device timing. It is [covered](proofs/Kernel/Spec/Execution.lean#L106) through step `t` as long as no user program has tried to execute an instruction that the x86 model does not implement ([`UserGap`](proofs/Kernel/Spec/Execution.lean#L100)). The theorems say nothing from that instruction onwards.

### Kernel guarantees

- [**`egressGuarantee`**](proofs/Kernel/Statements.lean#L32) says that every frame the network card emits passes the filter for the configured destination, and that every transmit request to the card is made inside a network send call by the original service process in slot 0.
- [**`confinementGuarantee`**](proofs/Kernel/Statements.lean#L57) says that the programs keep their roles, that no user instruction's result depends on memory hidden from its process, that user and network card writes stay in their own memory, and that the kernel runs only its own unmodified code. Except when the kernel runs on the service page table, no covered step depends on the contents of `/secret/api_token`, including user instructions, system calls, traps, non-maskable interrupts and DMA.
- [**`ingressGuarantee`**](proofs/Kernel/Statements.lean#L66) says that replacing rejected incoming frames by other rejected frames of the same length, which the network card handles the same way, changes no program's memory, no user CPU state, no accepted data and no output.
- [**`pinnedBootReachesUserMode`**](proofs/Kernel/Statements.lean#L71) says that at least one boot of the pinned image reaches user mode, so the three guarantees are not about an empty set of runs.
- [**`fullGuarantees`**](proofs/Kernel/Statements.lean#L79) and [**`fullGuaranteePremisesInhabited`**](proofs/Kernel/Statements.lean#L83) give the detailed versions of the three guarantees, which also cover the boot console, the service startup page and the kernel's copy routines, and show that valid starting states exist for every permitted image. Their parts are defined in [`ThreeGuarantees.lean`](proofs/Kernel/Spec/Guarantees/ThreeGuarantees.lean).

**The three guarantees in detail.** Each holds for every [permitted](proofs/Kernel/Spec/Guarantees/ConfiguredCheck.lean#L8) destination `d` (a nonzero unicast next-hop MAC and a nonzero TCP port, with any two IPv4 addresses), for the kernel image [`configured d`](proofs/Kernel/Spec/Guarantees/Configured.lean#L25) and for every covered prefix of every run:

```lean
theorem egressGuarantee :
  ∀ d, Permitted d → ∀ (r : Run (configured d)) t, r.Covered t → FramesFromService r t
theorem confinementGuarantee :
  ∀ d, Permitted d → ∀ (r : Run (configured d)) t, r.Covered t →
    RoleRights r t ∧ HiddenReadsConfined r t ∧ WritesConfined r t ∧ KernelSafeAt r t ∧
    TokenFileIsolated r t
theorem ingressGuarantee :
  ∀ d, Permitted d → ∀ (r : Run (configured d)) t, r.Covered t → RejectedFramesIsolated r t
```

- [`FramesFromService`](proofs/Kernel/Spec/CoveredRun/Run.lean#L45) says that each emitted frame is an unfragmented IPv4 TCP packet with valid checksums, from the card's MAC and the configured local address to the configured next hop, peer address and peer port. Each frame equals the bytes the service passed to its send call. This gives neither delivery nor authentication of the remote end, and the kernel leaves the payload to the sender.
- [`RoleRights`](proofs/Kernel/Spec/CoveredRun/Roles.lean#L17) says that whenever a program is about to run, it is a live process whose mappings stay inside its own slot. Only slot 0 has the network right, and slots 0 and 2 have no general file or fork right. Each end of the four boot pipes is held only by its owner.
- [`HiddenReadsConfined`](proofs/Kernel/Spec/CoveredRun/Run.lean#L52) says that the result of a user instruction does not depend on the kernel's code, data and stacks, the memory that holds file contents, or another slot's memory and page tables. It says nothing about which bytes the kernel copies to a program in a system call.
- [`TokenFileIsolated`](proofs/Kernel/Spec/CoveredRun/Run.lean#L66) compares one step at a time for **any** programs. Keep the same physical memory present and replace only the file payload (`inPayload 3`). The next observation, including the device journal, is identical and the next states agree everywhere outside that payload. The exception is exactly `CPL = 0` **and** `CR3 = slotPml4 0`, so the kernel can supply the file to the service. Metadata such as the size and owner returned by `stat` lies outside the payload. Copies already in service memory stay fixed in this comparison. The harness guarantees below cover those copies.
- [`WritesConfined`](proofs/Kernel/Spec/CoveredRun/Run.lean#L75) says that every CPU store on a user step lands in the running slot or, on entry to the kernel, in the trap frame or the frame of a delivered non-maskable interrupt. The network card writes only to its own memory.
- [`KernelSafeAt`](proofs/Kernel/Spec/CoveredRun/Run.lean#L98) says that the kernel's read-only bytes stay intact, maskable interrupts stay off, and the kernel executes only its own code. There is always a next step, unless the next user instruction is outside the x86 model. This holds even under an endless flood of non-maskable interrupts.
- [`RejectedFramesIsolated`](proofs/Kernel/Spec/CoveredRun/Run.lean#L108) compares two runs with the same boot, interrupts, arrival times and accepted frames. Each rejected frame may be replaced only by a rejected frame of the same length for which the card model chooses the same handling: the same action, buffers and metadata, apart from the hash. It does not cover inserting, deleting or delaying a frame. Passing the filter authenticates nobody: an accepted frame can come from anyone who can forge the configured peer address and port.

### Harness guarantees

A deployment selects one network destination, one HTTPS hostname and the second trust anchor. The kernel filter and the service use the same destination. The service uses the same 14-byte name for TLS and the HTTP `Host` header. It keeps GTS Root R1 and has a 525-byte slot for the second root.

All four theorems apply to every [task that fits either controller layout](proofs/Harness/Spec/Controller/Edition.lean). The word `pinned` in their names refers to the exact files for the chosen deployment ([`PinnedRun`](proofs/Harness/Spec/Headline/Run.lean#L18)). Both sides of every comparison use the same deployment. Some clauses hold outright. Others assume that the TLS library behaves as [`TlsLibraryContractAt`](proofs/Harness/Spec/Service/Observable.lean#L591) describes, and two also assume [`ProviderAuthentic`](proofs/Harness/Spec/Headline/Provider.lean#L12). `ProviderAuthentic` says that the provider's log contains each completed exchange of the run with its index, exact request body and raw response body. The log is looked up by a [run label](proofs/Harness/Spec/Agent/Service.lean#L50). The startup page of this release carries no label, so every run has the same empty label. An operator who relies on this assumption must therefore use a log that holds one run only.

- [**`pinnedEgressGuarantee`**](proofs/Harness/Statements.lean#L40) answers where the agent can send data and what it sends.
  - Every outgoing frame goes to the configured destination and comes from a send by the service.
  - If the startup page or token file is invalid, nothing is handed to TLS and no frame leaves the machine.
  - The controller writes a prefix of the requests determined by the task, earlier replies and tool results. Its 32 MiB limit includes every frame header and any partially written final request ([`CoreRequests`](proofs/Harness/Spec/Headline/Conversation.lean#L13)).
  - *With the TLS contract:* the bytes the service hands to TLS are the beginning of one fixed stream of HTTP requests to the provider, each with the API token as bearer token and a body built by a fixed rule. The bodies of all attempted requests total at most 32 MiB ([`AuthorizedWrites`](proofs/Harness/Spec/Service/Observable.lean#L227)). The payload of every outgoing frame is bytes that TLS produced ([`WireFromTls`](proofs/Harness/Spec/Headline/Wire.lean#L86)).
- [**`pinnedConfinementGuarantee`**](proofs/Harness/Statements.lean#L79) answers whether a program can leave its role or reach a secret.
  - [`ApiTokenAccess`](proofs/Harness/Spec/Headline/ApiToken.lean) says the service takes its API token only from `/secret/api_token`. It rejects a startup page containing a credential. Any accepted token equals the entire file. [`ServiceTokenRead`](proofs/Harness/Spec/Headline/ApiToken.lean) gives the exact length and bytes returned on the service’s next user step for a writable 1,024-byte buffer and a file of 1 to 1,024 bytes.
  - The dedicated call returns `-EPERM` to any other caller that returns to user mode. No process, including the service, can use `read` or `readv` on this inode. [`HostSecretIsolated`](proofs/Harness/Spec/Tools/Observable.lean#L325) protects the file from changes and rules out an open descriptor for it. These facts require no assumption about TLS or the provider. They do not rule out a peer returning the same bytes in a response.
  - *With the TLS contract:* the service clears the startup page and the tracked temporary buffers before using a pipe. It clears its private access record by exit. This leaves the protected file in place ([`KeyScrubbed`](proofs/Harness/Spec/Service/Observable.lean#L252)).
  - *With the TLS contract:* take two runs that differ only in [the bytes of `/secret/api_token`](proofs/Harness/Spec/Headline/Conversation.lean), with tokens of equal length and the same provider replies. The bytes the service writes to the controller agree up to the first difference, if there is one. At that point one run sends the fixed "unavailable" reply, because a clock check failed or because the longer request left less room for the saved conversation. Nothing is claimed after that point ([`RepliesAgree`](proofs/Harness/Spec/Service/Observable.lean#L370)).
- [**`pinnedIngressGuarantee`**](proofs/Harness/Statements.lean#L124) answers what an outsider can change.
  - Swapping rejected frames changes nothing, as in the kernel guarantee.
  - *With the TLS contract and an authentic provider:* every command that tools receives was asked for in a reply the provider gave to a request of this conversation, in order and at most once. If the provider gave no reply, no command reaches tools ([`OrderedCommands`](proofs/Harness/Spec/Headline/Conversation.lean#L42), [`NoUnansweredCommands`](proofs/Harness/Spec/Headline/Conversation.lean#L54)).
  - Tools runs a command only if it is one of the seven with well-formed arguments ([`CommandsAccepted`](proofs/Harness/Spec/Tools/Observable.lean#L70)). Its own file calls follow a short model of the workspace, stay inside `/work` and never use the network ([`WorkspaceCalls`](proofs/Harness/Spec/Tools/Observable.lean#L314)).
  - A child program started by `run` may try any path. It still cannot read the token file, use the network or change a file outside `/work` ([`ChildConfinement`](proofs/Harness/Spec/Tools/Observable.lean#L331)).
  - Files outside `/work` are as they were when the first program started ([`FilesOutsideWorkUnchanged`](proofs/Harness/Spec/Tools/Observable.lean#L190)).
- [**`pinnedBootWitness`**](proofs/Harness/Statements.lean#L173) gives two boots for every permitted deployment and task. One has no interrupts, the other is interrupted. Both use a public one-byte token file and reach user mode in the service with the process and pipe tables in place. They stop before the service reads the file.

### What the theorems do not say

- **The agent may send the workspace to the provider and may replace the compiler.** The path `/work/bin/tinycc` is in the writable workspace. The tools image contains the initial compiler bytes. A later run could execute different bytes at the same path. The confinement guarantees allow arbitrary child code. They do not establish that the compiler translates C correctly or that a reported result is true.
- **Privacy of the traffic.** `pinnedEgressGuarantee` has one more clause, [`WirePrivacy`](proofs/Harness/Spec/Headline/Wire.lean#L111). It limits how well an observer of the outgoing frames can tell two conversations apart by the sum of two terms: how well the observer tells TLS output from simulated output, and how often the traffic patterns (frame count, order, sizes and headers) differ. The theorem bounds neither term, and the clause follows almost directly from `WireFromTls`. It is not a privacy guarantee. The traffic pattern and the timing are visible, and the theorem says nothing about the strength of TLS.
- **Progress.** These are safety properties. A run may block, loop or stop being covered. Nothing is proved about a handshake completing or a task finishing.
- **The Lean witnesses stop at the first entry to user mode.** No theorem exhibits a run with a TLS handshake, a request or a tool call. The [hardware run](#tested-on-real-hardware) shows a completed task with a custom prompt.
- **Kernel work for programs other than the service.** The memory statements cover user instructions, the three copy routines and the service's memory. They do not cover, for example, the kernel loading a program image in `exec` or copying pages in `fork` for another program.
- **Timing and physical channels.** Cache, speculation, power and timing channels, physical access, reset and power loss are out of scope.
- **Other binaries.** Changing the installed project or modifying controller or service bytes outside the specified fields requires a new harness proof. The kernel guarantees still apply to any programs the loader accepts.

### Assumptions and trusted components

This verification rests on the following:

- **Lean's kernel.** The proofs are checked by Lean 4.36.0 with its three standard axioms (`propext`, `Quot.sound` and `Classical.choice`). The comparator also runs Nanoda on all ten theorems.
- **The statements.** The kernel and harness statements are trusted as written, along with the definitions they use in [`proofs/Kernel/Spec/`](proofs/Kernel/Spec/) and [`proofs/Harness/Spec/`](proofs/Harness/Spec/). Neither imports any proof.
- **The x86 semantics.** The instruction semantics in the pinned `x86` package must match the server's Intel Xeon processor on every covered step. The model has one logical processor, so all other processors must stay halted.
- **Execution coverage.** The real processor does not stop at an instruction the model lacks. Applying a theorem to a run requires that the programs stay within the modelled instructions up to the point of interest. A valid program file could leave coverage at its first instruction.
- **Boot.** Firmware, GRUB and the kernel's 32-bit start code are trusted to load the image and the modules and to leave the processor in the modelled state. The model also assumes a 2,900 MHz invariant timestamp counter, no leftover device DMA and no other PCI device decoding the kernel's device addresses. It cannot represent the firmware's protected memory range (SMRR), which must stay clear of all memory the kernel uses.
- **Devices and platform.** The ENA network card and the serial port must behave as our hand-written models say. There is no IOMMU: the card must derive every address from what the driver gave it. Nothing else may read or write memory, which excludes management firmware, other devices and the cloud operator.
- **The TLS library.** Seven harness clauses assume `TlsLibraryContractAt` for Mbed TLS 3.6.8, a condition on its control flow, memory use, system calls and network callbacks. The proofs do not verify the library, its cryptography or certificate checks. The operator must validate the chosen hostname, trust anchors and peer. A correctly sized byte string need not encode a valid certificate.
- **The provider.** Command origin assumes `ProviderAuthentic` for the exchanges between the guest and its HTTPS endpoint. In a relay deployment this is the guest’s conversation with the relay. Neither the relay nor its upstream connection and translations are verified. How the provider handles the prompts, code and results it receives is outside the model, and the provider may ask for destructive commands inside `/work`.
- **Randomness.** The 32-byte seed for `getrandom` comes from the boot command line. Its entropy, freshness and secrecy are assumed.

The trusted models behind the kernel theorems, and where they differ from what we measured, are listed in [proofs/Kernel/Spec/Guarantees/README.md](proofs/Kernel/Spec/Guarantees/README.md).

### Tested on real hardware

For the assumptions about the machine there is no Lean proof, only a model. We tested the parts we could on AWS `c6i.metal` servers. The hardware test programs, the boot probe and the recorded traces are omitted from this release.

- **Boot state.** A read-only probe, loaded by the same GRUB build at the same address as the kernel, printed the processor registers at the first 64-bit instruction, the firmware memory map and the PCI settings on two fresh servers. The model uses these readings. The probe also showed that the protected memory range lies in reserved memory.
- **Network card.** Two bare-metal test programs drove a real ENA card through reset, bring-up, 300 rounds of TCP echo that wrap both rings, 66,000 frames across the 16-bit counter wrap, queue teardown and malformed admin commands. A Lean program replays the recorded traces against the card model. Non-maskable interrupts, failed or offline boots and most device activity across a reset were not exercised.
- **Compiling C on bare metal.** On 22 December 2026 we changed the prime-counting task from 10,000 to 20,000 and ran it on a fresh AWS `c6i.metal`. The model asked the guest to write `/work/primes.c` and run it. TinyCC compiled the sieve in the guest. The guest reported `2262` and exit status `0`. Our relay served as the provider and logged three authenticated exchanges. The [longer offline tests](harness-checks/native-c/README.md) exercise 25 tool turns.

For the prime-counting run the service read its API token from `/secret/api_token` and authenticated `relay.internal` on TCP port 8787. The relay's own OpenAI credentials stayed on the relay. It translated the task and tools into a Codex session, turned calls and final messages into guest-facing JSON and forwarded the guest's tool results. A relay transcript alone cannot establish that OpenAI authored a particular command.

These tests are evidence about particular runs. They do not attest a machine, and the proofs do not depend on them.

## Build

The table shows the reference build. The kernel image is a file in this repository. The three programs are stored as bytes in Lean files, and their source is in `agent/`.

| Binary | Bytes | SHA-256 | Where the reference bytes are |
|---|---:|---|---|
| Kernel | 69,456 | `3c0eaee454212870cd2d546ed5dbf65ea7b309798253bc842facb99872192f03` | `kernel/artifacts/kernel-aws-metal.elf` |
| Service | 242,968 | `d6cbbf2798ed8040c7b15e6f27fd8679f0a090beb6319e2b859383fa1322aa3b` | `proofs/Harness/Spec/Images/Service.lean` |
| Tools | 486,248 | `2f2765b6197bf8146e5e7868341237a3b770b2f7830e3853b8e0326c862c82db` | `proofs/Harness/Spec/Images/Tools.lean` |
| Controller, prime-counting task | 13,464 | `3da6bed27dca16ee49f94b22b86efe31c577f38395b453db66471b1d29c0fde5` | `proofs/Harness/Spec/Images/Controller.lean` |
| Controller, denial task | 13,464 | `0b016fc0c1d0969b9e78f8f5e467baa9ec3c1229023c80e0b2590938337d22ac` | `proofs/Harness/Spec/Images/Controller.lean` |

For the prime-counting run below, the tools matched the reference image. Changing `10000` to `20000` changed exactly one byte of the controller at offset `0x22a0`. The kernel and service used the relay network profile, and the service used the relay hostname and certificate authority. Each SHA-256 below matched the measurement printed by GRUB. The Lean deployment checker accepted all four files together for that destination and task.

| File on 22 December | Bytes | SHA-256 |
|---|---:|---|
| `kernel.elf` | 69,456 | `bf007d73b4255bae4435ee7976bd7ebf66fc5b4a92d83f78d8c4efe9c2f4e550` |
| `service.elf` | 242,968 | `e581dba630c35695054dc1c087c1a3af86ac2c5564fe5e949b5d58be6347bbc8` |
| `tools.elf` | 486,248 | `2f2765b6197bf8146e5e7868341237a3b770b2f7830e3853b8e0326c862c82db` |
| `core.elf` | 13,464 | `56ec01e6a88fdb89091aaca2852109da8fa8eaa2e30c98e416fff945e040030b` |

The [denial task](agent/controller/extended/task.txt) asks the model to write and run `/work/denial.c`. The program should call `fopen("/secret/api_token", "r")` once and close any returned handle without reading it. A passing result requires the child to report `/secret/api_token: Permission denied` and exit with status 1. The tools reject paths outside `/work` before making a system call, so a direct tool rejection cannot demonstrate this.

Build on x86-64 Linux with a C development environment and the compiler versions in `PINS.toml` (Clang and `ld.lld` 18.1.8). You also need matching `llvm-ar`, `llvm-ranlib`, `llvm-objcopy`, `llvm-objdump` and `llvm-nm`, plus `nm`, `objdump`, Python 3.11 or newer, `make`, `curl`, `tar` with gzip and bzip2, `sha256sum` and the GTS Root R1 and R4 certificates in `/etc/ssl/certs`. Compare the results byte for byte with the reference images.

```sh
# 1. Rebuild the kernel from kernel/ and compare it with the pinned image and the Lean files.
make -C kernel artifacts

# 2. Rebuild the service, both controllers and the tools. The build downloads and checks
#    Mbed TLS 3.6.8, TinyCC and musl 1.2.5, then compares the programs with the Lean files
#    byte for byte. It compiles no Lean.
bash agent/build.sh build/agent

# 3. Compare the bytes in the Lean files with the current reference hashes.
python3 harness-checks/check_images.py
```

The build writes all three programs to each layout’s directory. Only `core.elf` differs. The stock controller in `build/agent/compact/` uses the prime-counting task, and the one in `build/agent/extended/` uses the denial task.

**Use your own task.** [Generate and check a controller and its first HTTP request](audit/deployments/README.md#choosing-a-task) without recompiling. Use any nonempty UTF-8 task without NUL. Choose `--template compact` for up to 186 bytes after JSON escaping or `--template extended` for up to 682 bytes. The provider sees any spaces used to fill the field.

The [compiler build](agent/compiler/README.md) bundles TinyCC with the guest port of musl and the link inputs. [The image check](harness-checks/check_images.py) compares the compiler embedded in `tools.elf` with its [standalone SHA-256](harness-checks/roles.sha256). The compiler and its output use the guest's system calls. Run them only in the guest.

For an [offline integration test](harness-checks/native-c/README.md), run `python3 -B harness-checks/native-c/qemu.py build/agent`. It uses a scripted service in QEMU to exercise compilation, compiler errors, program output and exit status. Add `--scenario long` for 25 tool turns with 137 distinct calls, or `--scenario duplicate` to check that reusing the first ID stops the controller before either command in the rejected batch runs. Run `python3 -B harness-checks/native-c/history.py` to test the service’s C decoder and history checks separately. These tests use no live network or credentials.

**Choose a destination.** The reference kernel sends to the test address `203.0.113.42:443`. To use another destination, build the kernel and the service from a network profile as described under [Run on AWS](#run-on-aws). The service hostname must consist of 14 bytes chosen from lowercase ASCII letters, digits, dots and hyphens. The logical HTTPS port stays 443 even if the physical TCP port differs.

After the Lean build, follow the [four-file check](audit/deployments/README.md) with the exact files and independent boot measurements. It passes the files to [the Lean checker](proofs/audit/deployments/Check.lean). [`Harness.Proofs.acceptedImages`](proofs/Harness/Proofs/Guarantees/SegmentClose.lean#L14) connects a successful image comparison to both sets of guarantees for one deployment. Hashes alone cannot establish membership without the corresponding files. The same guide explains how [`deploy/relay-images.py`](deploy/relay-images.py) prepares the images for a private relay.

## Run on AWS

[`deploy/aws.sh`](deploy/aws.sh) boots one kernel image with one set of harness programs on an EC2 bare-metal server and records the serial console. `c6i.metal` is the only hardware the kernel supports. For the prime-counting run we used its disk builder with a private relay profile and a separate launcher to capture the serial console and provider log.

```sh
export AWS_REGION=...             # region of the subnet
export AWS_SUBNET_ID=...          # a subnet that contains the guest address of the kernel image
export AWS_SECURITY_GROUP_ID=...  # a security group that allows only the traffic you intend
bash deploy/aws.sh first-run kernel/artifacts/kernel-aws-metal.elf build/agent/compact
```

The launcher records the console for `WATCH_SECONDS` (180 seconds by default), then checks the measurements and terminates the instance. The console goes silent after boot, so the launcher cannot tell whether a task has finished. Set `WATCH_SECONDS` long enough for boot and the task. A longer window increases the time billed by AWS.

The script does four things.

1. Before reading a token or making an AWS call, it checks the staged kernel and service against one permitted deployment, the tools against their pin and the controller against the stock images or the task supplied with `--template` and `--task`. It builds a GRUB boot disk with the four checked images and one protected file. The protected file holds the API token. Set `RELAY_TOKEN_FILE` to the path of a file with a short-lived API token for your relay, and keep the provider's own credentials on the relay. For a direct deployment, set `PROVIDER_KEY_FILE` to a file with the provider's API token instead. Set at most one. The builder accepts 1 to 1,024 ASCII letters, digits, dots, underscores or hyphens and strips an optional trailing newline. With neither variable set, the file contains a single NUL byte, which the service rejects. Treat the disk and temporary snapshot as sensitive.
2. It uploads the disk as a temporary EBS snapshot and AMI and starts one server from it. The server gets the guest address that is built into the kernel image and no public address.
3. It records the serial console in `build/aws/NAME/serial.txt`. It compares GRUB’s four measurements with `build/aws/NAME/boot.sha256`. A missing, duplicate or mismatched measurement fails the run. The token is excluded. This checks image identity, without attesting the hardware or authenticating the choice of TLS peer.
4. It terminates the server and deletes the AMI and the snapshot. This also happens after a failure or Ctrl-C.

**This costs money.** The script starts a billable bare-metal server. The run takes about four minutes. The script then waits until the server has shut down, which takes about 15 minutes for bare metal. With `DISK_ONLY=1` it builds and checks the boot disk and makes no AWS call. It uses the AWS account of your AWS CLI configuration and contains no account details. The comment at the top of the script lists every setting and the tools it needs.

**Reaching the destination.** The reference address `203.0.113.42` is reserved for testing. The example above boots the reference pair, which cannot reach a model on the public Internet. For a direct route, copy `kernel/boot/synthetic.json` to a separate profile, set `"profile": "reserved"` and fill in your addresses. The [stock service builder](agent/service/profile.py) fixes `api.openai.com`, TCP port 443 and the two GTS roots. It checks the result against the profile before publishing it. A read-only block holds the network settings, so even a router MAC such as `00:00:5e:00:01:01` leaves the instructions unchanged.

Build both images from the same profile. Choose `compact` or `extended` for the stock controller and tools.

```sh
profile=/absolute/path/to/profile.json
layout=compact
programs="build/custom/$layout"
make -C kernel ena METAL_NET="$profile"
bash agent/service/service.sh "$programs" --network "$profile"
cp "build/agent/$layout/core.elf" "build/agent/$layout/tools.elf" "$programs/"
python3 harness-checks/check_pair.py --pair kernel/build/kernel-aws-metal.elf "$programs/service.elf"
```

The last command checks that both files encode the same permitted destination and match every fixed byte of the reference images. It cannot validate the route or the choice of peer. After a successful check, use `DISK_ONLY=1 bash deploy/aws.sh custom-check kernel/build/kernel-aws-metal.elf "$programs"` to check the disk locally. To launch a billable server with those files, omit `DISK_ONLY=1` and choose a fresh run name.

We have not tested that direct route on hardware. The recorded runs used a private relay in the same subnet and a service configured for it. The deployment script neither provisions the relay nor builds its client.

## Check the proofs

The check script, `scripts/check.sh`, has these modes:

```sh
bash scripts/check.sh sources        # seconds: the kernel image and the program bytes in the Lean files
bash scripts/check.sh build          # build every proof and print the axioms; no comparator
bash scripts/check.sh proofs         # build every proof, then check the theorems and their axioms
bash scripts/check.sh comparator     # only compare the ten theorems with Lean and Nanoda
```

They need the Lean toolchain named in `proofs/lean-toolchain` (install it with [elan](https://github.com/leanprover/elan)), Python 3.11 or newer, `git` and `llvm-objdump`. Lake downloads the two packages pinned in `proofs/lake-manifest.json` on first use: the x86 model [lean-x86](https://github.com/intrinsic-technologies/lean-x86) and its proof library [lean-x86-proofs](https://github.com/intrinsic-technologies/lean-x86-proofs). The full build needs a large machine. Our CI runs it on 32 vCPUs with 256 GiB of memory. The Lean build alone has also passed on 32 vCPUs with 64 GiB.

**The comparator.** `proofs` runs Lean's comparator on all ten theorems. You can also run it on its own with `bash scripts/check.sh comparator` (Linux with bubblewrap and user namespaces). Add `kernel` or `harness` to check one set. Each challenge file, `proofs/Kernel/Statements.lean` or `proofs/Harness/Statements.lean`, imports only the specification and states its theorems with `sorry` in place of each proof:

```lean
theorem egressGuarantee :
  ∀ d, Permitted d → ∀ (r : Run (configured d)) t, r.Covered t → FramesFromService r t := by sorry
```

`proofs/Kernel/Proofs/` and `proofs/Harness/Proofs/` prove the same names separately. The comparator checks that each proved theorem states exactly the challenge's statement and uses only the three permitted axioms, and checks the proofs with both Lean's kernel and Nanoda. The names and axioms are listed in [`proofs/comparator.kernel.json`](proofs/comparator.kernel.json) and [`proofs/comparator.harness.json`](proofs/comparator.harness.json).

To check deeply nested proofs, the [build script](scripts/build-nanoda.sh) sets the stack size to 1 GiB per worker in Nanoda's temporary command-line program. It verifies the source archive against `PINS.toml` and leaves the checker library unchanged.

For a careful review, read the definitions the statements use: the name of a predicate can stay the same while its meaning changes.

## Repository structure

```text
.
├── README.md
├── PINS.toml         toolchain versions, package commits and the kernel image hash
├── assets/           the diagram in this README
├── proofs/           the Lean workspace
│   ├── Kernel/       the kernel's specification, statements and proofs
│   ├── Harness/      the specification, statements and proofs for the three harness programs
│   └── audit/        the Lean program that checks the four files of a deployment
├── kernel/           the kernel's source (C and assembly) and the proved image
├── agent/            the source and build scripts of the three harness programs
├── deploy/           aws.sh, which boots the kernel and the harness on an AWS bare-metal server
├── harness-checks/   checks of the program images and the offline test of compiling C
├── audit/            the check of the four files of a deployment
└── scripts/          check.sh and the helpers it uses
```

**Notices.** `service.elf` contains Mbed TLS 3.6.8, which is licensed under Apache-2.0 or GPL-2.0-or-later. The service build downloads its source and keeps a copy of its licence next to the binary. `tools.elf` includes TinyCC and a port of musl. See the [compiler notices](agent/compiler/licenses/) and [instructions for rebuilding and relinking](agent/compiler/README.md).
