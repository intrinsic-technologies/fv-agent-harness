import Kernel.Proofs.FamilyVmPhysMunmap
import Kernel.Proofs.FamilyVmPhysBrkRow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtDispatchEntry IssuedCall AnswerWords GuardBytes
  PidStep slotNum current_load same_current OutsideCall AtSchedule raxCell rax_field Reply stateCell
  state_field rax_inside)
open Kernel.Proofs.Direct.Assembly.Slice (CheckedTick LaterUser UserResources PeerState PeerImage)
open Kernel.Proofs.Direct.ProcessRun (RoleBytes role_inside field_nat field_load fieldAddr)
open Kernel.Proofs.Direct.UserAlloc (BrkBounds)
open Kernel.Proofs.Direct.UserMap (ReloadEvent)
open Kernel.Proofs.Direct.Schedule (cell procTF procTF_nat)
open Kernel.Proofs.Direct.NetRun.DenialVisit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

section
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
  {s : Fin 16} {x u : View} {v : Addr} {k : Nat}

theorem munmapScheduled {z t : View} {m : Ram} {d : PlatformState} (h : Unmap.Returned s u v z)
    (sched : AtSchedule t) (fr : Frame Inputs z.ram m) (eq : t.ram = memStore m (raxCell s) v)
    (mt : Matches t (view d)) (ready : SlotModel.Ready w e d) : Kernel.Proofs.Direct.SlotModel.UserAlloc.Scheduled s u v (view d) := by
  have store : Frame (offResult s) m t.ram := eq.symm ▸ storeResult s m v
  have tbl : Frame BootPT.area z.ram d.cpu.external :=
    (fr.mono fun _ a => Direct.Inputs.tables a).trans
      ((show Frame BootPT.area m t.ram by rw [eq]; exact raxTables s m v).trans (matchTables mt))
  refine ⟨⟨mt.pc.trans sched.pc,by rw [mt.regs,sched.sp],by rw [mt.regs,sched.tf],
    (mt.mem.load (by direct_bounds)).trans sched.ret⟩,?_,?_,
    fun img => imageVia (h.effect.image img) tbl ready,fun bounds => ?_⟩
  · have wt : WordAt t.ram (raxCell s) v := by
      rw [eq]
      exact WordAt.write _ _ _
    exact wt.frame mt.mem ((rax_inside s).mono (Q := Inputs) fun _ a => a.input).byte
  · exact (h.effect.frame.mono fun _ hp => hp.1.1).trans ((fr.mono fun _ hp => hp.2).trans
      ((store.mono fun _ hp => hp.1.2).trans (mt.mem.mono fun _ hp => hp.2)))
  · exact (resultBrk store ((h.effect.brk bounds).frame (fr.mono fun _ h => brkAreaInput h))).frame
      (mt.mem.mono fun _ h => brkAreaInput h)

omit [Kernel.Proofs.NetworkConfig] in
theorem scheduledWords {y : View} (words : ∀ q, q < 22 → WordAt u.ram (cell (procTF s) q) (SysTransition.trapWord x.regs q))
    (p : Kernel.Proofs.Direct.SlotModel.UserAlloc.Scheduled s u v y) : AnswerWords s x v y.ram := by
  intro q hq
  by_cases ax : q = 14
  · subst q
    have eq : cell (procTF s) 14 = raxCell s := (rax_field s).symm
    rw [ite_eq_left rfl,eq]
    exact p.value
  · rw [ite_eq_right ax]
    refine (words q hq).frame p.frame fun r hr => ⟨trapByte hq ax hr,?_⟩
    apply FsRun.Records.input
    have := cellByte s hq hr
    have sl := s.isLt
    unfold FsRun.Records
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem tfKept {s v : Fin 16} {p : Addr} (ne : v ≠ s) (hp : Window (procTF v).toNat 208 p) :
    OutsideCall s p ∧ Unmap.safe s p ∧ offResult s p ∧ Inputs p := by
  have sl := s.isLt
  have vl := v.isLt
  have nv : v.val ≠ s.val := fun h => ne (Fin.ext h)
  unfold Window at hp
  rw [procTF_nat] at hp
  exact keptAt (FsRun.Records.input (by unfold FsRun.Records; omega)) (by omega)
    (by unfold Window; omega) (by unfold Window; omega) (by unfold Window; omega)

end

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b a c : PlatformState}
  {j k l n : Nat} {i : Fin 16} {ip v : Addr}

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
