import Kernel.Proofs.NetRunLoadPlan
import Kernel.Proofs.RunServicePolicy
import Kernel.Proofs.RunServiceDriver

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Rx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunService (Active Running Reading cqBase phaseHit Held)
open Kernel.Proofs.Direct.SlotModel.NicAdmin (LoadCheck LoadSite LoadResult LoadWitness)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {boot x y : PlatformState} {i j h : Nat} {live : List RxCompletion}

def index (h : Nat) : Addr := (((BitVec.ofNat 8 h).setWidth 32 <<< 4).setWidth 64)

omit [Kernel.Proofs.NetworkConfig] in
theorem base (h : Nat) : 0x1605000#64 + index h = bump (cqBase h) := by
  rw [cqBase,bump,BitVec.ofNat_add]
  apply congrArg (fun u => 0x1605000#64 + u)
  apply BitVec.eq_of_toNat_eq
  simp only [index,BitVec.toNat_setWidth,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_ofNat]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem atZero (h : Nat) : bump (cqBase h) + bump 0 = bump (cqBase h) :=
  BitVec.add_zero _

omit [Kernel.Proofs.NetworkConfig] in
theorem entry (h off n : Nat) (bound : off+n ≤ 16) :
    Inside FlowCert.Dma (bump (cqBase h) + bump off) n := by
  rw [bump_add]
  unfold Inside bump cqBase
  rw [addr_nat (by omega)]
  refine ⟨by omega,by omega,?_⟩
  intro p lo hi
  change 0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem sameAddress {a b : View} (m : Matches a b) (am : AddrMode) (len : Nat) :
    b.ea am len = a.ea am len := by
  rcases a with ⟨pc,rs,fl,ram⟩
  rcases b with ⟨pc',rs',fl',ram'⟩
  obtain ⟨hp,hr,_,_⟩ := m
  change pc' = pc at hp
  change rs' = rs at hr
  subst pc' rs'
  rfl

structure Observed (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (boot : PlatformState) (h : Nat) (live : List RxCompletion) (pc : Addr) (op : Form)
    (i : Nat) (x : PlatformState) (j : Nat) (y : PlatformState) : Prop where
  result : LoadResult w e sig pc op i x j y
  held : ∀ d ∈ live, Frame (Held d) x.cpu.external y.cpu.external
  sample : ∃ k a o more, j = k+1 ∧ Span e sig (HighCert.Interruption w e sig) i x k a ∧
    Matches (view x) (view a) ∧ LoadWitness w e sig pc op k a y o ∧
    Running e sig boot k h (live ++ more) a ∧ Active e sig boot h (live ++ more) j y

abbrev pollOp := Direct.NicAdmin.load32 1 (.base 1 (.d32 0x1605000))

omit [Kernel.Proofs.NetworkConfig] in
theorem pollAddress (reg : (view x).regs[1] = index h) :
    (view x).ea (.base 1 (.d32 0x1605000)) 6 = bump (cqBase h) := by
  change (view x).regs[1] + 0x1605000 = _
  rw [reg,BitVec.add_comm]
  exact base h

end Kernel.Proofs.Direct.SlotModel.NetRun.Rx
