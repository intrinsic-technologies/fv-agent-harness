import Kernel.Proofs.NicExecAttrHost
import Kernel.Proofs.PortCodecResetHistory
import Kernel.Proofs.ColdGuardPagingNicState

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PortCodec
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions BootPair EntryRestore.Handoff Kernel.Proofs.Registry

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 330000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {model a b c : PlatformState} {k i j : Nat}

structure AtHost (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (model : PlatformState) (i : Nat) (b : PlatformState) (j : Nat) (c : PlatformState) : Prop where
  entry : AtResetPC w e sig model i b
  path : Span e sig (PC.protect (NicAdmin.ReadCheck w e sig)) i b j c
  elapsed : i + 221 ≤ j
  call : NicAdmin.Attr.HostCall w e sig model b j c
  state : ∃ p l a k, Ramfs.Returned w e sig model p l a ∧
    62 ≤ k ∧ k+10+Paging.cost ≤ l ∧ ResetState w e sig model k a.cpu.GPR j c
  ramfs : Ramfs.Ready w c.cpu.external
  files : BootFiles w c.cpu.external
  prior : PC.Before (traceWith e sig model) j
  strings : StringReady c

theorem hostFrame (call : NicAdmin.Attr.HostCall w e sig model b j c) :
    Frame (nicFixed w) b.cpu.external c.cpu.external := by
  apply call.frame.mono
  intro p hp
  refine ⟨⟨hp.1,hp.2.1⟩,?_⟩
  have off := hp.2.2.1
  unfold Window at *
  omega

theorem AtResetPC.host (entry : AtResetPC w e sig model i b)
    (hb : Booted pin w e model) (pc : b.cpu.RIP = 0x2098a0) :
    Resume.PlanCost e sig (PC.protect (NicAdmin.ReadCheck w e sig)) 221 i b
      (AtHost w e sig model i b) := by
  have original := entry
  obtain ⟨⟨p,l,a,_,_,ret,_,post,_⟩,ramfs,files,_,cur,prior,strings,_⟩ := entry
  rcases post.exit with ⟨branch,_⟩ | ⟨_,_,_,_,_,report⟩
  · obtain ⟨k,lo,hi,state⟩ := branch.state
    rcases branch.exit with ⟨_,_,_,_,_,_,_,_,init⟩ | ⟨_,_,fail⟩
    · apply (NicAdmin.Attr.hostPlan hb.2.1 cur init).history.weaken
      rintro j c ⟨path,elapsed,call⟩
      have fr := hostFrame call
      have next := state.report.read (path.map fun _ _ _ _ _ q => q.1) call.ready fr
      exact ⟨original,path,elapsed,call,
        ⟨p,l,a,k,ret,lo,hi,call.ready,next,call.cursor,call.words state.words⟩,
        ramfs.nic hb.1 fr,files.nic hb.1 fr,prior.through cur.state cur.covers path,
        call.strings.ready strings⟩
    · exact absurd (pc.symm.trans fail) (by decide)
  · exact absurd (pc.symm.trans report.pc) (by decide)

theorem AtHost.tables (out : AtHost w e sig model i b j c) (hb : Booted pin w e model) :
    UserRun.TableFrame model c :=
  (out.entry.mac.1.tables hb).trans ((hostFrame out.call).mono fun _ => Gdt.fixed hb.1)

theorem AtHost.count (out : AtHost w e sig model i b j c) :
    X86Proofs.memLoad c.cpu.external 0x62a9e0 16 = 0 := by
  obtain ⟨_,_,_,_,_,_,_,state⟩ := out.state
  exact state.words.count

end Kernel.Proofs.Direct.PortCodec
