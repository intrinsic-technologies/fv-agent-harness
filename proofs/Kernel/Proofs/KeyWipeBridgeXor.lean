import Kernel.Proofs.KeyWipeBridgeXorStep
import Kernel.Proofs.KeyWipeBridgeStartup
import Kernel.Proofs.EntryRestoreHandoffStart

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.KeyHandoff
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.PageTable (privatePage)
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {w w' : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {online : Bool}
variable {a b b' c d x y z : PlatformState} {i j j' k m n : Nat} {o r : StepObs}

variable {pc next : Addr} {reg : BitVec 5} {op : Form} {f : Regs → Regs}

structure XorGate (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (online : Bool) (pc : Addr)
    (i : Nat) (a : PlatformState) : Prop extends WipeCaller w e sig b online i a where
  ip : a.cpu.RIP = pc

def XorCheck (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  Registry.PC.protect (NicExec.Guarded w e sig)

theorem XorGate.retire (h : XorGate w e sig b online pc i a)
    (he : EnvValid c6iMetalLayout e) (s : XorSite pc next reg op) :
    Resume.PlanCost e sig (XorCheck w e sig) 1 i a (XorGate w e sig b online next) := by
  apply (s.plan (i := i) (sig := sig) he h.ready h.ip).history.weaken
  rintro j c ⟨path,_,step⟩
  obtain ⟨ip,sp,fr⟩ := step.post s
  obtain ⟨scheduled,init,prior,journal,cpu⟩ := h.advance path
    (fun chk => by
      have empty := chk.1.tracked.quiet.2.2
      obtain ⟨m,ret,mem⟩ := chk.1.retired
      refine ⟨chk.1.ring,.quiet chk.1,empty,⟨?_,m,ret,mem.mono fun _ hp => .inr (hp.bar _)⟩,
        .guarded chk⟩
      rw [empty]
      intro _ hit
      contradiction)
    step.ready fr
  have stack := fr.mono (fun _ hp => Inputs.stable h.ready.cpu.world hp)
  have caller : WipeCaller w e sig b online j c :=
    ⟨step.ready,cpu.root.trans h.root,scheduled.kernel.data,scheduled.state,scheduled.prior,
     scheduled.service,scheduled.pages,scheduled.status,init,prior,journal,sp.trans h.sp,
     (stack.load (n := 64) EntryRestore.Handoff.stackGuard).trans h.ret⟩
  exact ⟨caller,ip⟩

inductive XorProgram : Nat → Addr → (Regs → Regs) → Prop
  | last {pc : Addr} {reg : BitVec 5} {op : Form} : XorSite pc 0x208c49 reg op → XorProgram 1 pc (id ∘ xorClear reg)
  | cons {n : Nat} {pc next : Addr} {reg : BitVec 5} {op : Form} {g : Regs → Regs} : XorSite pc next reg op → XorProgram n next g →
      XorProgram (1+n) pc (g ∘ xorClear reg)

omit [Kernel.Proofs.NetworkConfig] in
theorem xorProgram : XorProgram 9 0x208c33 Borrow.wiped :=
  .cons xor208c33 (.cons xor208c35 (.cons xor208c37 (.cons xor208c39
    (.cons xor208c3b (.cons xor208c3e (.cons xor208c41 (.cons xor208c44 (.last xor208c47))))))))

theorem XorProgram.run (program : XorProgram n pc f) (h : XorGate w e sig b online pc i a)
    (he : EnvValid c6iMetalLayout e) :
    Resume.PlanCost e sig (XorCheck w e sig) n i a (WipeEntry w e sig b online) := by
  induction program generalizing i a with
  | last s =>
    apply (h.retire he s).weaken
    exact fun post => ⟨post.toWipeCaller,post.ip⟩
  | cons s _ ih => exact (h.retire he s).bind fun post => ih post

theorem XorGate.plan (h : XorGate w e sig b online 0x208c33 i a)
    (he : EnvValid c6iMetalLayout e) :
    Resume.PlanCost e sig (XorCheck w e sig) 9 i a (WipeEntry w e sig b online) :=
  xorProgram.run h he

theorem XorCheck.kernel (h : XorCheck w e sig i a c o) : WipeKernel e sig i a c o :=
  ⟨Clean.guarded h.1,h.1.1.ring⟩

theorem XorGate.toRestoreChecked (h : XorGate w e sig b online 0x208c33 i a)
    (he : EnvValid c6iMetalLayout e) :
    Resume.PlanCost e sig (WipeKernel e sig) 101 i a (WipeRestore w e sig b) :=
  ((h.plan he).map (Q := WipeKernel e sig) (fun _ _ _ _ _ chk => chk.kernel)).bind (m := 92)
    fun post => post.toRestoreChecked he

end Kernel.Proofs.Direct.KeyHandoff
