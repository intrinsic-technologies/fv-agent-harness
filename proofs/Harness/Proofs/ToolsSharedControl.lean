import Harness.Proofs.ToolsSharedJournal
import Harness.Proofs.ToolsSharedOutcomes

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace JobChannel.HTTPS.Agent.ToolsShared
open X86.Machine Kernel.Spec.Platform Kernel.Spec.Layout Harness.Spec.Runtime
open _root_.JobChannel.Harness KernelRamfs
open JobChannel.Startup JobChannel.Broker.Linked.Binary ToolsEffects
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k l j z n : Nat} {p : Fin 16} {ops : List KernelOp}
  {val : Low.Word}

def Procedure (wire : Bool) (r : KernelRun) (j z : Nat) (p : Fin 16) (n : Nat) :=
  ∃ (v : Low.Irq.View) (k h t x last : Nat) (P : Nat → Prop),
    v.real = r ∧ v.cut last = z ∧ Body v j k h t p n P ∧ h ≤ t ∧ t ≤ x ∧
    Low.Irq.Low.ExcEntry.Returned v x last p ∧
    DispatchAbi wire v j h p n P ∧ Low.Irq.Release.syscallInputs n v h P ∧ P t ∧ Lifecycle v h t p n

theorem Routed.procedure {wire : Bool} (a : Routed wire r j z p n val) :
    Procedure wire r j z p n := by
  cases a with
  | returned b abi order next ret =>
    exact ⟨_,_,_,_,_,_,_,rfl,rfl,b,order,next,ret,abi,b.start.input,b.post,b.lifecycle abi⟩

def ControlEntry (r : KernelRun) (j : Nat) :=
  let cpu := (r.state j).cpu
  let n := cpu.GPR[0].toNat
  Entered r j 1 ∧
    ((n = 0 ∧ cpu.GPR[7] = 0) ∨ (n = 1 ∧ cpu.GPR[7] = 1) ∨ n = 24 ∨ n = 27)

def Resumed (r : KernelRun) (z : Nat) :=
  (r.state z).cpu.CPL = 3 ∧ (r.state z).cpu.CR3 = c6iMetalLayout.slotPml4 1

def RunBranch (r : KernelRun) (j : Nat) (ops : List KernelOp) :=
  ∃ pre req s q xs, pre <+: ops ∧ BodyPath r pre req [firstSite .run] j 1 s q xs ∧
    AtSyscall s ∧ ((r.state j).cpu.GPR[0].toNat = 24 → s.RIP = pcAt 0x1d2d)

def Lifetime (r : KernelRun) (j : Nat) (ops : List KernelOp) :=
  let cpu := (r.state j).cpu
  ∃ pre req q xs, pre <+: ops ∧ SelectedBy r pre req [firstSite .run] ∧
    Permitted q cpu.GPR[0] cpu.GPR[7] cpu.GPR[6] cpu.GPR[2] cpu.GPR[10] ∧
    Schedule [firstSite .run] (indexOfPc cpu.RIP :: xs) (following (indexOfPc cpu.RIP)) ∧
    (cpu.GPR[0].toNat = 24 → [0x1d0e,0x1cc7,0x1c6d,0x1c56,0x1c43].Sublist xs)

theorem RunBranch.lifetime (h : RunBranch r j ops) : Lifetime r j ops := by
  obtain ⟨pre,req,s,q,xs,part,path,trap,ip⟩ := h
  obtain ⟨_,selected,permit,_,_,order,_⟩ := path.syscall trap
  exact ⟨pre,req,q,xs,part,selected,permit,order,
    fun wait => (runLifetime path.project.2.2 trap).2.1 (ip wait)⟩

inductive ReturnCut (r : KernelRun) (j l : Nat) : Prop where
  | pending : (∀ t, j < t → t ≤ l → ¬ Resumed r t) → ReturnCut r j l
  | done {z : Nat} {v : Low.Word} :
      Routed true r j z 1 (r.state j).cpu.GPR[0].toNat v → z ≤ l →
      (∀ t, j < t → t < z → ¬ Resumed r t) → ReturnCut r j l

inductive Tick (r : KernelRun) (j l : Nat) (ops : List KernelOp) : Prop where
  | other : ¬ ControlEntry r j → Tick r j l ops
  | wire : (r.state j).cpu.GPR[0].toNat < 2 → ReturnCut r j l → Tick r j l ops
  | child : RunBranch r j ops → ReturnCut r j l → Tick r j l ops

def Controls (r : KernelRun) (k l : Nat) (ops : List KernelOp) :=
  ∀ j, k ≤ j → j < l → Tick r j l ops

structure Syscalls (r : KernelRun) (k l : Nat) (ops : List KernelOp) : Prop where
  projected : ∀ pre a post act, ops = pre ++ a :: post → a.request.attempt = some act →
    Procedure false r a.entry a.finish a.caller (nr act.op)
  internal : ∀ j, k ≤ j → j < l → ControlEntry r j →
    (2 ≤ (r.state j).cpu.GPR[0].toNat → Lifetime r j ops) ∧
    ∀ t, j < t → t ≤ l → Resumed r t →
      ∃ z v, z ≤ t ∧ KernelReturn r j z 1 (r.state j).cpu.GPR[0].toNat v ∧
        Procedure true r j z 1 (r.state j).cpu.GPR[0].toNat

theorem Tick.checked (h : Tick r j l ops) (entry : ControlEntry r j) :
    (2 ≤ (r.state j).cpu.GPR[0].toNat → Lifetime r j ops) ∧
    ∀ t, j < t → t ≤ l → Resumed r t →
      ∃ z v, z ≤ t ∧ KernelReturn r j z 1 (r.state j).cpu.GPR[0].toNat v ∧
        Procedure true r j z 1 (r.state j).cpu.GPR[0].toNat := by
  have step : (2 ≤ (r.state j).cpu.GPR[0].toNat → Lifetime r j ops) ∧ ReturnCut r j l := by
    cases h with
    | other no => exact (no entry).elim
    | wire lt ret => exact ⟨fun ge => (Nat.not_lt_of_ge ge lt).elim,ret⟩
    | child branch ret => exact ⟨fun _ => branch.lifetime,ret⟩
  refine ⟨step.1,?_⟩
  intro t lo hi resumed
  cases step.2 with
  | pending no => exact (no t lo hi resumed).elim
  | done call _ no =>
    exact ⟨_,_,Nat.le_of_not_lt (fun lt => no t lo lt resumed),call.kernel,call.procedure⟩

end JobChannel.HTTPS.Agent.ToolsShared
