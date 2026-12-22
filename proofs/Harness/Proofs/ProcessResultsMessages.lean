import Harness.Proofs.ToolsSharedLib
import Harness.Spec.Channel.Harness.Transcript

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

namespace JobChannel.HTTPS.Agent.ProcessResults
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open ToolsArgs (CStringAt)
open _root_.JobChannel.Harness (literal)

variable {s : CPU} {addr : Word} {xs : Bytes}

inductive Message : Word → Bytes → Prop where
  | truncation : Message 0x1000032a2 (literal "\n[... truncated]")
  | emptyFile : Message 0x100003300 (literal "(empty file)")
  | oversize : Message 0x10000311c (literal "tools: non-text or oversized output")
  | invalidArgs : Message 0x100003243 (literal "tools: invalid arguments or path denied")
  | emptyDir : Message 0x10000300d (literal "(empty directory)")
  | badLength : Message 0x100003202 (literal "mode must be between 0 and 0777")
  | badDigit : Message 0x100003169 (literal "mode must be octal")
  | modeOf : Message 0x1000030b2 (literal "mode of ")
  | nowMode : Message 0x10000303b (literal " is now 0")
  | wrote : Message 0x100003115 (literal "wrote ")
  | bytesTo : Message 0x1000031aa (literal " bytes to ")
  | renamed : Message 0x100003222 (literal "renamed ")
  | arrow : Message 0x10000319a (literal " -> ")
  | directory : Message 0x1000032d9 (literal "directory")
  | regular : Message 0x10000330d (literal "regular file")
  | mode : Message 0x100003232 (literal ", mode 0")
  | owner : Message 0x1000031b5 (literal ", owner uid ")
  | size : Message 0x10000301f (literal ", size ")
  | uid : Message 0x100003072 (literal " bytes (you are uid 2)")
  | pid : Message 0x1000030a1 (literal "[pid ")
  | exited : Message 0x100003288 (literal " exited with status ")
  | killed : Message 0x100003045 (literal " killed by signal ")
  | endStatus : Message 0x10000317c (literal "]\n")
  | execFailed : Message 0x1000032b3 (literal "execve failed: ")
  | openQuote : Message 0x1000032d6 (literal "(\"")
  | failed : Message 0x1000032f4 (literal "\") failed: ")
  | access : Message 0x1000031d1 (literal " (permission denied by the kernel)")
  | permission : Message 0x100003140 (literal " (operation not permitted by the kernel)")
  | missing : Message 0x10000326b (literal " (no such file or directory)")
  | nameopen : Message 0x10000306d (literal "open")
  | nameread : Message 0x1000030cc (literal "read")
  | namewrite : Message 0x100003090 (literal "write")
  | namegetdents64 : Message 0x1000030f2 (literal "getdents64")
  | namestat : Message 0x10000329d (literal "stat")
  | namechmod : Message 0x100003000 (literal "chmod")
  | namerename : Message 0x100003089 (literal "rename")
  | namepipe2 : Message 0x10000309b (literal "pipe2")
  | namefork : Message 0x1000032e3 (literal "fork")
  | namewait4 : Message 0x10000319f (literal "wait4")
  | nameEPERM : Message 0x100003027 (literal "EPERM")
  | nameENOENT : Message 0x10000302d (literal "ENOENT")
  | nameEIO : Message 0x1000030ae (literal "EIO")
  | nameENOEXEC : Message 0x10000323b (literal "ENOEXEC")
  | nameEBADF : Message 0x100003105 (literal "EBADF")
  | nameECHILD : Message 0x1000030a7 (literal "ECHILD")
  | nameEAGAIN : Message 0x1000032c8 (literal "EAGAIN")
  | nameENOMEM : Message 0x1000031fb (literal "ENOMEM")
  | nameEACCES : Message 0x1000032cf (literal "EACCES")
  | nameEFAULT : Message 0x100003006 (literal "EFAULT")
  | nameEEXIST : Message 0x1000032ed (literal "EEXIST")
  | nameENOTDIR : Message 0x100003058 (literal "ENOTDIR")
  | nameEISDIR : Message 0x1000030d4 (literal "EISDIR")
  | nameEINVAL : Message 0x10000322b (literal "EINVAL")
  | nameEMFILE : Message 0x100003060 (literal "EMFILE")
  | nameENOSPC : Message 0x100003034 (literal "ENOSPC")
  | nameEPIPE : Message 0x100003067 (literal "EPIPE")
  | nameENOSYS : Message 0x1000030db (literal "ENOSYS")
  | nameENOTEMPTY : Message 0x100003190 (literal "ENOTEMPTY")
  | nameEOther : Message 0x10000310b (literal "E?")

theorem Message.source (tag : Message addr xs) (image : Loaded s.external) :
    CStringAt s addr xs := by
  cases tag with
  | truncation => exact ⟨readOnly image 0x2a2 (by decide) (by decide +kernel),by decide⟩
  | emptyFile => exact ⟨readOnly image 0x300 (by decide) (by decide +kernel),by decide⟩
  | oversize => exact ⟨readOnly image 0x11c (by decide) (by decide +kernel),by decide⟩
  | invalidArgs => exact ⟨readOnly image 0x243 (by decide) (by decide +kernel),by decide⟩
  | emptyDir => exact ⟨readOnly image 0xd (by decide) (by decide +kernel),by decide⟩
  | badLength => exact ⟨readOnly image 0x202 (by decide) (by decide +kernel),by decide⟩
  | badDigit => exact ⟨readOnly image 0x169 (by decide) (by decide +kernel),by decide⟩
  | modeOf => exact ⟨readOnly image 0xb2 (by decide) (by decide +kernel),by decide⟩
  | nowMode => exact ⟨readOnly image 0x3b (by decide) (by decide +kernel),by decide⟩
  | wrote => exact ⟨readOnly image 0x115 (by decide) (by decide +kernel),by decide⟩
  | bytesTo => exact ⟨readOnly image 0x1aa (by decide) (by decide +kernel),by decide⟩
  | renamed => exact ⟨readOnly image 0x222 (by decide) (by decide +kernel),by decide⟩
  | arrow => exact ⟨readOnly image 0x19a (by decide) (by decide +kernel),by decide⟩
  | directory => exact ⟨readOnly image 0x2d9 (by decide) (by decide +kernel),by decide⟩
  | regular => exact ⟨readOnly image 0x30d (by decide) (by decide +kernel),by decide⟩
  | mode => exact ⟨readOnly image 0x232 (by decide) (by decide +kernel),by decide⟩
  | owner => exact ⟨readOnly image 0x1b5 (by decide) (by decide +kernel),by decide⟩
  | size => exact ⟨readOnly image 0x1f (by decide) (by decide +kernel),by decide⟩
  | uid => exact ⟨readOnly image 0x72 (by decide) (by decide +kernel),by decide⟩
  | pid => exact ⟨readOnly image 0xa1 (by decide) (by decide +kernel),by decide⟩
  | exited => exact ⟨readOnly image 0x288 (by decide) (by decide +kernel),by decide⟩
  | killed => exact ⟨readOnly image 0x45 (by decide) (by decide +kernel),by decide⟩
  | endStatus => exact ⟨readOnly image 0x17c (by decide) (by decide +kernel),by decide⟩
  | execFailed => exact ⟨readOnly image 0x2b3 (by decide) (by decide +kernel),by decide⟩
  | openQuote => exact ⟨readOnly image 0x2d6 (by decide) (by decide +kernel),by decide⟩
  | failed => exact ⟨readOnly image 0x2f4 (by decide) (by decide +kernel),by decide⟩
  | access => exact ⟨readOnly image 0x1d1 (by decide) (by decide +kernel),by decide⟩
  | permission => exact ⟨readOnly image 0x140 (by decide) (by decide +kernel),by decide⟩
  | missing => exact ⟨readOnly image 0x26b (by decide) (by decide +kernel),by decide⟩
  | nameopen => exact ⟨readOnly image 0x6d (by decide) (by decide +kernel),by decide⟩
  | nameread => exact ⟨readOnly image 0xcc (by decide) (by decide +kernel),by decide⟩
  | namewrite => exact ⟨readOnly image 0x90 (by decide) (by decide +kernel),by decide⟩
  | namegetdents64 => exact ⟨readOnly image 0xf2 (by decide) (by decide +kernel),by decide⟩
  | namestat => exact ⟨readOnly image 0x29d (by decide) (by decide +kernel),by decide⟩
  | namechmod => exact ⟨readOnly image 0x0 (by decide) (by decide +kernel),by decide⟩
  | namerename => exact ⟨readOnly image 0x89 (by decide) (by decide +kernel),by decide⟩
  | namepipe2 => exact ⟨readOnly image 0x9b (by decide) (by decide +kernel),by decide⟩
  | namefork => exact ⟨readOnly image 0x2e3 (by decide) (by decide +kernel),by decide⟩
  | namewait4 => exact ⟨readOnly image 0x19f (by decide) (by decide +kernel),by decide⟩
  | nameEPERM => exact ⟨readOnly image 0x27 (by decide) (by decide +kernel),by decide⟩
  | nameENOENT => exact ⟨readOnly image 0x2d (by decide) (by decide +kernel),by decide⟩
  | nameEIO => exact ⟨readOnly image 0xae (by decide) (by decide +kernel),by decide⟩
  | nameENOEXEC => exact ⟨readOnly image 0x23b (by decide) (by decide +kernel),by decide⟩
  | nameEBADF => exact ⟨readOnly image 0x105 (by decide) (by decide +kernel),by decide⟩
  | nameECHILD => exact ⟨readOnly image 0xa7 (by decide) (by decide +kernel),by decide⟩
  | nameEAGAIN => exact ⟨readOnly image 0x2c8 (by decide) (by decide +kernel),by decide⟩
  | nameENOMEM => exact ⟨readOnly image 0x1fb (by decide) (by decide +kernel),by decide⟩
  | nameEACCES => exact ⟨readOnly image 0x2cf (by decide) (by decide +kernel),by decide⟩
  | nameEFAULT => exact ⟨readOnly image 0x6 (by decide) (by decide +kernel),by decide⟩
  | nameEEXIST => exact ⟨readOnly image 0x2ed (by decide) (by decide +kernel),by decide⟩
  | nameENOTDIR => exact ⟨readOnly image 0x58 (by decide) (by decide +kernel),by decide⟩
  | nameEISDIR => exact ⟨readOnly image 0xd4 (by decide) (by decide +kernel),by decide⟩
  | nameEINVAL => exact ⟨readOnly image 0x22b (by decide) (by decide +kernel),by decide⟩
  | nameEMFILE => exact ⟨readOnly image 0x60 (by decide) (by decide +kernel),by decide⟩
  | nameENOSPC => exact ⟨readOnly image 0x34 (by decide) (by decide +kernel),by decide⟩
  | nameEPIPE => exact ⟨readOnly image 0x67 (by decide) (by decide +kernel),by decide⟩
  | nameENOSYS => exact ⟨readOnly image 0xdb (by decide) (by decide +kernel),by decide⟩
  | nameENOTEMPTY => exact ⟨readOnly image 0x190 (by decide) (by decide +kernel),by decide⟩
  | nameEOther => exact ⟨readOnly image 0x10b (by decide) (by decide +kernel),by decide⟩

theorem Message.range (tag : Message addr xs) :
    0x100003000 ≤ addr.toNat ∧ addr.toNat + xs.length + 1 ≤ 0x100003320 := by
  cases tag <;> decide +kernel

end JobChannel.HTTPS.Agent.ProcessResults
