import Kernel.Proofs.ProcessSwitch
import Kernel.Proofs.CheckedRefinement
import Kernel.Spec.Guarantees.ProcessView.Steps

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.PageTable

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {i : Fin 16} {j l : Nat} {ip result : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem unchanged (focus : UserState.Focus i x.cpu.external)
    (fr : Frame (UserState.Reads i) x.cpu.external y.cpu.external) :
    ProcessView.Unchanged i x y :=
  ⟨UserState.slot_frame fr,fun _ _ _ => (focus.address_frame fr).symm,
    fun p hp _ => fr p (.inl hp)⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem afterCopy {out : Addr → Prop} (copy : ProcessView.Frame i x y out)
    (fr : ProcessView.Unchanged i y z) : ProcessView.Frame i x z out :=
  ⟨fun p hp => (fr.tables p hp).trans (copy.tables p hp),
    fun v wr p => (copy.mappings v wr p).trans (fr.mappings v wr p),
    fun p hp skip => (fr.bytes p hp id).trans (copy.bytes p hp skip)⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem bytesAt {va : Nat} {data : List UInt8} (fr : ProcessView.Unchanged i x y)
    (bytes : ProcessView.BytesAt x i va data) : ProcessView.BytesAt y i va data := by
  intro d hd
  obtain ⟨wr,p,hit,load⟩ := bytes d hd
  exact ⟨wr,p,(fr.mappings _ wr p).mp hit,
    (fr.bytes p (userByteAddress_in_slot hit) id).trans load⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem floatingPoint (eq : VectorFpRegsEq y.cpu x.cpu) :
    ProcessView.FloatingPoint x y := by
  obtain ⟨vec,_,mx,st,ctrl,status,tag,_,_,ip,dp,op⟩ := eq
  refine ⟨fun g => ?_,mx,st,?_,?_,op,?_,dp,fun g => ?_⟩
  · rw [vec]
  · rw [ctrl]
  · rw [status]
  · rw [ip]
  · rw [tag]

theorem Returned.registers (h : Returned w e sig b j i ip result l y)
    (sim : Refinement.Match e sig b) (lt : j < l) :
    ProcessView.Registers (traceWith e sig b) j l ∧
    (traceWith e sig b l).cpu.GPR[0] = result ∧
    ProcessView.pid (traceWith e sig b) l i = ProcessView.pid (traceWith e sig b) j i := by
  have cov := sim.covered.mpr h.covered
  have last := (sim.state cov).trans h.actual
  have pre := sim.state (cov.mono (Nat.le_of_lt lt))
  have post := sim.state (cov.mono (Nat.succ_le_of_lt lt))
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · rw [last,post]
    exact h.rip
  · rw [last,pre]
    exact h.flags
  · intro g hg ne
    rw [last,post,pre,h.regs g hg,ite_eq_right ne]
    rfl
  · rw [last]
    exact h.regs 0 (by decide)
  · unfold ProcessView.pid
    rw [last,pre]
    exact h.saved.pid

end Kernel.Proofs.Direct.ProcessSwitch
