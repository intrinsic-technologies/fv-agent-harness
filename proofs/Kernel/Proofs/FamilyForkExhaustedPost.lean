import Kernel.Proofs.FamilyForkExhausted
import Kernel.Proofs.FamilyForkFrame
import Kernel.Proofs.RoleLoaderResourceQueued
import Kernel.Proofs.RunServiceExit
import Kernel.Proofs.FlowCertAssemblyResourceVisit
import Kernel.Proofs.ProcessDescriptorsPid

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Direct.Schedule (procTF procTF_nat cell OutsideTF)
open SlotModel.SysTransition (IssuedCall PidStep AtDispatchEntry ScheduledAnswer OutsideFork
  OutsideCall raxCell trapWord)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b a x d : PlatformState}
  {k n k' h l : Nat} {i : Fin 16} {ip : Addr}

theorem exhaustedFrame (fa : ForkWithTrapWords w e sig b k i h x) (ex : Exhausted w e i x d) :
    Frame (OutsideFork i) (traceWith e sig b k).cpu.external d.cpu.external := by
  have ra := SysTransition.rax_nat i
  have store : Frame (OutsideCall i) (forkStack (view x).regs x.cpu.external)
      (memStore (forkStack (view x).regs x.cpu.external) (raxCell i)
        (0xfffffffffffffff5 : Addr)) := by
    refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
    intro q hq lo hi
    apply hq.1
    unfold Window
    rw [procTF_nat]
    omega
  intro q hq
  exact (ex.memory q hq.1).trans ((store q hq.2.1).trans
    ((fork_stack_frame (view x).regs x.cpu.external q hq.2.2).trans
      (fa.frame q ⟨hq.2.1,hq.1⟩)))

theorem exhaustedWords (fa : ForkWithTrapWords w e sig b k i h x) (ex : Exhausted w e i x d) :
    SysTransition.AnswerWords i (view (traceWith e sig b (k+1))) 0xfffffffffffffff5
      d.cpu.external := by
  have saved : ∀ t, t < 22 → WordAt (forkStack (view x).regs x.cpu.external)
      (cell (procTF i) t) (trapWord (view (traceWith e sig b (k+1))).regs t) := by
    intro t ht
    apply (fa.words t ht).frame (fork_stack_frame (view x).regs x.cpu.external)
    intro q hq
    have tf := procTF_nat i
    have atT : (cell (procTF i) t).toNat = (procTF i).toNat + 8*t := addr_sum _ _ (by omega)
    unfold Window
    rw [addr_sum _ _ (by omega)]
    omega
  exact (SysTransition.answer_write saved _).transfer ex.memory

theorem exhaustedPost (src : Assembly.Slice.LaterUser w e sig b k (traceWith e sig b k) i)
    (call : IssuedCall w e sig b k i n ip)
    (pre : Span e sig (PidStep w e sig) (k+1) (traceWith e sig b (k+1)) k' a)
    (ent : AtDispatchEntry w e sig b k i ip k' a)
    (first : Span e sig (FStep w e sig) k' a h x) (fa : ForkWithTrapWords w e sig b k i h x)
    (scan : Span e sig (FStep w e sig) h x l d) (ex : Exhausted w e i x d)
    {cost : Nat} (long : k+1+cost ≤ l) :
    RunGuardCold.Altered.Post w e sig b k i ip 0xfffffffffffffff5 cost l d ∧
      Assembly.Slice.UserResources w d := by
  have hw := call.call.landed.world
  have fr := exhaustedFrame fa ex
  have guards := OutsideFork.guards fr
  have whole : Span e sig (FStep w e sig) k' a l d := first.trans scan
  have answer : ScheduledAnswer w e (traceWith e sig b) k i 0xfffffffffffffff5 d :=
    ⟨ex.selected,ex.data.ordinary fa.ordinary,⟨ex.schedule,exhaustedWords fa ex,guards⟩⟩
  obtain ⟨owner,ch⟩ := src.user.system.channels
  obtain ⟨rolesK,chK⟩ := call.pidRegistry pre ch
  have fixK := ProcessDescriptors.Fixed.pidRegistry call pre src.user.system.fixed
  have rolesL := RunGuardCold.Altered.Step.rolesAlong
    (whole.map fun _ _ _ _ _ s => s.altered) ent.state ent.covered rolesK
  have back : Frame Inputs a.cpu.external (traceWith e sig b k).cpu.external :=
    fun q hq => (ent.frame q hq).symm
  have tablesAD : Frame FsRun.TableBytes a.cpu.external d.cpu.external :=
    fun q hq => ((OutsideFork.tables fr) q hq).trans (back q hq.records.input)
  have rolesAD : Frame RoleBytes a.cpu.external d.cpu.external :=
    fun q hq => (guards q (.inr hq)).trans (back q (.inl (role_workspace hq)))
  have kle : k ≤ k' := by
    have := pre.fold (fun t _ => k+1 ≤ t) (Nat.le_refl _) fun _ _ _ _ h _ _ => Nat.le_succ_of_le h
    omega
  have chL := FsRun.Channels.of_span chK ⟨k,kle,src.user.cpu.ready.slot.user.cpl⟩ ent.state
    ent.covered whole (fun _ _ _ _ s => s.edge) (FsRun.TableBytes.channels tablesAD)
    (fun v live => by
      have eq : FieldEq a d v lm.procStateOff := role_eq rolesAD v (by decide) (by decide)
      unfold FieldEq field at eq
      unfold Transport.live at live ⊢
      first | (rw [eq]; exact live) | (rw [← eq]; exact live)) rolesL
  have fixL := ProcessDescriptors.Fixed.of_spanC fixK ⟨k,kle,src.user.cpu.ready.slot.user.cpl⟩ ent.state
    ent.covered whole (fun _ _ _ _ s => ⟨s.edge,s.altered.kernel.priv.1⟩) (FsRun.TableBytes.channels tablesAD)
    (fun v live => by
      have eq : FieldEq a d v lm.procStateOff := role_eq rolesAD v (by decide) (by decide)
      unfold FieldEq field at eq
      unfold Transport.live at live ⊢
      first | (rw [eq]; exact live) | (rw [← eq]; exact live)) rolesL
  have tables : FsRun.RuntimeTables w d.cpu.external :=
    src.resources.tables.of_present (OutsideFork.tables fr) ex.selected.ready.present
  have start := BootLayout.resourceIssued src.resources.io src.resources.dma call
  have mid := BootLayout.resourcePidSpan hw start.1 start.2 pre
  have fin := whole.fold (fun _ z => SlotModel.DwordCompare.Write.Resources z.cpu.external ∧
      FlowCert.DmaBacked z.cpu.external) mid
    fun _ _ _ _ old edge s => ⟨old.1.kernel hw edge s.altered.kernel,
      RunService.replay_aperture edge s.altered.kernel.replays old.2⟩
  have rbytes : Frame Assembly.Slice.ResourceBytes (traceWith e sig b k).cpu.external
      d.cpu.external := by
    apply fr.mono
    intro q hq
    refine ⟨hq.records.input,hq.call i,?_⟩
    have r := hq.records
    unfold FsRun.Records at r
    unfold Window
    omega
  have res : Assembly.Slice.UserResources w d := src.resources.keep tables fin rbytes
  refine ⟨⟨⟨k',a,pre,ent,whole.map fun _ _ _ _ _ s => s.altered⟩,long,answer,
    (answer.state i).trans ent.origin.runnable,
    (SysTransition.same_current guards).trans ent.origin.current,
    ⟨owner,chL⟩,tables,?_,OutsideFork.peers src.peers fr,fixL⟩,res⟩
  intro q hq
  have inp := hq.input
  have rg := hq.range
  refine (fr q ⟨inp,?_,?_⟩).trans (call.call.frame q inp).symm
  · unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    omega
  · unfold Window
    omega

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
