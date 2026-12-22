import Kernel.Proofs.ChildRowReadSpec
import Kernel.Proofs.ChildKeepWide

namespace Kernel.Proofs.Direct.ChildRow
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.PrepCopy Kernel.Proofs.Direct.SlotModel
open Kernel.Proofs.Direct.SlotModel.SysTransition
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {K : Addr → Prop} {C : Prop} {J : Addr → UInt8 → Prop}
  {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {p : Fin 16}
  {j t : Nat} {a c d : PlatformState} {o : StepObs}

def withHeaders (K : Addr → Prop) (q : Addr) : Prop := K q ∨ ChildKeep.Headers q

private theorem offHeaders {q : Addr} (body : Body p q) : ¬ ChildKeep.Headers q := by
  rintro ⟨i,hi⟩
  exact ChildKeep.AllRows.not_header i hi ⟨p,body⟩

theorem avoidHeaders (avoid : ReadAvoid K p) : ReadAvoid (withHeaders K) p := by
  constructor
  · intro q keep
    exact Or.elim keep (avoid.nmi q) fun h => (ChildKeep.Wide.AllRows.of_header h).nmi
  · intro i hi keep
    refine Or.elim keep (avoid.head i hi) (offHeaders (p := p) ?_)
    have := Pipe.head_nat p
    unfold Body Window
    rw [addr_sum _ _ (by omega)]
    omega
  · intro i hi keep
    refine Or.elim keep (avoid.count i hi) (offHeaders (p := p) ?_)
    have := Pipe.count_nat p
    unfold Body Window
    rw [addr_sum _ _ (by omega)]
    omega

variable [Kernel.Proofs.NetworkConfig]

theorem CommitCheck.headers (hw : valid w)
    (h : CommitCheck C (withHeaders K) J w e sig p j a t c d o) :
    CommitCheck C K J w e sig p j a t c d o ∧
      Frame ChildKeep.Headers c.cpu.external d.cpu.external := by
  have code := h.1.1.1
  have tame := code.check.1
  have old : ReadCheck C K J w e sig t c d o :=
    ⟨⟨code.1.1,⟨⟨fun q v mem hq => tame.1.1 q v mem (.inl hq),tame.1.2⟩,tame.2⟩,
      code.check.2⟩,code.2⟩
  refine ⟨⟨⟨⟨old,h.1.1.2⟩,h.1.2⟩,h.2⟩,?_⟩
  have step := code.1.1.1
  have avoid : StoresAvoid ChildKeep.Headers e sig t c :=
    fun q v mem hq => tame.1.1 q v mem (.inr hq)
  obtain ⟨_,ret,fr⟩ := RunService.cpu_frame step.replays avoid
  exact fr.trans (device_frame_on step.edge ret step.dma (SysTransition.trap_bar step)
    fun _ hq => (ChildKeep.Wide.AllRows.of_header hq).nic hw)

end Kernel.Proofs.Direct.ChildRow
