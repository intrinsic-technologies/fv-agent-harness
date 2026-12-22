import Kernel.Proofs.NicExecDirectionReport
import Kernel.Proofs.ColdGuardPagingNicBarPC

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry EntryRestore.Handoff
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {i j n : Nat} {b c : PlatformState} {R : Resume.Post}

theorem stopStoresPC (plan : Resume.PlanCost e sig (NicBar.Checked w e sig) n i b R)
    (h : NicBar.Ready w e b) (skip : PC.skip b) :
    Resume.PlanCost e sig (PC.protect (NicBar.Checked w e sig)) n i b
      (fun j c => StringStep b c ∧ R j c) := by
  apply (NicBar.protectCost plan h.cpu.free skip).history.weaken
  rintro _ _ ⟨path,_,post⟩
  exact ⟨StringStep.through path (fun _ _ _ _ q => .bar q.1),post⟩

theorem stopProgramPC (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (idle : EgressRun.Unposted b.nic.dev) (ip : b.cpu.RIP = 0x20944e)
    (base : b.cpu.GPR[3] = 0xa8000054) :
    Resume.PlanCost e sig (PC.protect (NicBar.Checked w e sig)) 3 i b (fun j c =>
      StringStep b c ∧ NicBar.Ready w e c ∧ c.cpu.RIP = 0x209462 ∧ c.cpu.GPR = b.cpu.GPR ∧
      c.nic.dev = {resetting := true} ∧
      regWord c.nic.cfg c.cpu.external Reg.mmioResp 8 = 0x1600000 ∧
      Frame (NicAdmin.Protected w) b.cpu.external c.cpu.external ∧
      ∃ k a, ResetWrite w e sig 0x209454 i b k a ∧
        NicAdmin.ResetPost w e sig .resetting 0x209462 k a j c) :=
  stopStoresPC (stopProgram he h idle ip base) h (by unfold PC.skip; rw [ip]; decide)

def ThroughReset (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (b : PlatformState) (j : Nat) (c : PlatformState) : Prop :=
  ∃ k a l d, Span e sig (ClearStep w e sig) i b k a ∧
    ResetWrite w e sig 0x209454 k a l d ∧ Span e sig NicAdmin.Silent l d j c

theorem ThroughReset.noTx (pre : ThroughReset w e sig i b j c) :
    Span e sig EgressRun.QuietTx i b j c := by
  obtain ⟨k,a,t,x,clear,cmd,path⟩ := pre
  have calls : Span e sig EgressRun.QuietTx i b k a :=
    clear.map fun _ _ _ _ _ u => u.1.noTx
  exact (calls.trans cmd.noTx).trans (path.map fun _ _ _ _ _ s => noTxOfSilent s)

def BootThroughReset (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (b : PlatformState) (j : Nat) (c : PlatformState) : Prop :=
  ∃ k a l d, Span e sig (ClearStep w e sig) i b k a ∧
    ResetWrite w e sig 0x209454 k a l d ∧ Span e sig NicAdmin.Silent l d j c ∧
    Span e sig (RunIngress.BootCheck e sig) l d j c

theorem BootThroughReset.toThroughReset (log : BootThroughReset w e sig i b j c) :
    ThroughReset w e sig i b j c := by
  obtain ⟨k,a,l,d,clear,cmd,path,_⟩ := log
  exact ⟨k,a,l,d,clear,cmd,path⟩

theorem BootThroughReset.noTx (log : BootThroughReset w e sig i b j c) :
    Span e sig EgressRun.QuietTx i b j c :=
  log.toThroughReset.noTx

theorem BootThroughReset.extend {l : Nat} {d : PlatformState}
    (pre : BootThroughReset w e sig i b j c) (post : Span e sig NicAdmin.Silent j c l d)
    (boot : Span e sig (RunIngress.BootCheck e sig) j c l d) :
    BootThroughReset w e sig i b l d := by
  obtain ⟨k,a,t,x,clear,cmd,path,hist⟩ := pre
  exact ⟨k,a,t,x,clear,cmd,path.trans post,hist.trans boot⟩

def RetryLog (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (b : PlatformState) (j : Nat) (c : PlatformState) : Prop :=
  Span e sig (Quiet w e sig) i b j c ∨
    ∃ k a, Span e sig (Quiet w e sig) i b k a ∧ ResetWrite w e sig 0x20947b k a j c

theorem toExitResetPC (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (idle : EgressRun.Unposted b.nic.dev) (pc : b.cpu.RIP = 0x209471)
    (base : b.cpu.GPR[3] = 0xa8000054)
    (ok : b.cpu.GPR[0].setWidth 32 ≠ 0 → b.nic.dev = NicAdmin.ResetPhase.resetting.device) :
    Resume.Plan e sig (PC.protect (StopStep w e sig)) i b (fun j c =>
      StringStep b c ∧ AtExit w e sig i b j c ∧
      c.nic.dev = NicAdmin.ResetPhase.resetting.device ∧ RetryLog w e sig i b j c) := by
  have test := (testWaitPC (i := i) (sig := sig) he h pc).history.plan
  refine (test.map (Q := PC.protect (StopStep w e sig))
    fun _ _ _ _ _ q => ⟨.inl (.guard q.1),q.2⟩).bind ?_
  rintro k a ⟨path,_,fields,post⟩
  have quiet : Span e sig (Quiet w e sig) i b k a := path.map fun _ _ _ _ _ q => q.1.1
  have none : Span e sig EgressRun.QuietTx i b k a := quiet.map fun _ _ _ _ _ q => q.noTx
  have ip := post.pc
  split at ip
  · have retry := stopRetry (sig := sig) (i := k) he post.ready
      (unpostedThrough quiet h.dma idle) ip (by rw [post.regs,base])
    have step := stopStoresPC retry post.ready (by unfold PC.skip; rw [ip]; decide)
    refine (step.map (Q := PC.protect (StopStep w e sig))
      fun _ _ _ _ _ u => ⟨.inr u.1,u.2⟩).plan.weaken ?_
    rintro j c ⟨bar,out⟩
    exact ⟨fields.trans bar,⟨out.issued.ready,out.issued.pc,out.issued.regs.trans post.regs,
      post.frame.trans out.frame,none.trans out.noTx⟩,out.reset,.inr ⟨k,a,quiet,out⟩⟩
  next nz =>
    have reset := (NicAdmin.ResetPhase.quiet_span (r := .resetting) (ok nz) h.dma quiet).1
    exact .here ⟨fields,⟨post.ready,ip,post.regs,post.frame,none⟩,reset,.inl quiet⟩

end Kernel.Proofs.Direct.NicExec
