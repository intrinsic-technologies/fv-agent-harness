import Kernel.Proofs.ProcessForkExhausted
import Kernel.Proofs.ProcessForkPhysical

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Direct.Schedule (procTF procTF_nat cell OutsideTF)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall OutsideCall ForkNM trapWord AnswerWords)
open Kernel.Proofs.Direct.NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open ProcessFiles (ForkCopyFrom ForkPeers preparedPeers)
open Assembly.Slice (UserResources)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b d f x : PlatformState} {k n h t l : Nat} {i c : Fin 16} {ip : Addr}

theorem copyCapability (src : ForkCopyFrom w e sig b k i ip h x c t f) :
    field (traceWith e sig b k) i lm.procCanForkOff ≠ 0 := by
  have roles : Frame RoleBytes (traceWith e sig b k).cpu.external f.cpu.external :=
    (ForkNM.guards src.frame).mono fun _ hp => .inr hp
  have word : memLoad (traceWith e sig b k).cpu.external (fieldAddr i 712) 32 = 1 :=
    (roles.load (n := 32) (role_inside i (off := 712) (by decide) (by decide))).symm.trans
      src.copy.pre.fork
  intro z
  have := (field_load (traceWith e sig b k) i (off := 712) (by decide)).symm.trans word
  have z' : Transport.procField lm (traceWith e sig b k) i 712 = 0 := z
  rw [z'] at this
  exact absurd this (by decide)

theorem copyIssueReads (entry : PhysicalEntry LiveQueueVisits w e sig b k i)
    (call : IssuedCall w e sig b k i n ip)
    (src : ForkCopyFrom w e sig b k i ip h x c t f) (v : Fin 16) :
    Frame (UserState.Reads v) (traceWith e sig b k).cpu.external f.cpu.external := by
  obtain ⟨u,a,pre,_,head⟩ := src.entry.1
  obtain ⟨_,_,scan,prep⟩ := src.route
  have body : Span e sig (Direct.Schedule.SaveCheck w e sig i) u a t f :=
    ((head.trans scan).map (Q := Direct.Schedule.SaveCheck w e sig i)
      (fun _ _ _ _ _ hit => .inl hit.altered.kernel)).trans
        (prep.map fun _ _ _ _ _ hit => hit.elim (fun g => .inl g.altered.kernel) (fun g => g.1.1))
  have hw := entry.here.boot.1
  have issued : Frame (UserState.Reads v) (traceWith e sig b k).cpu.external
      (traceWith e sig b (k+1)).cpu.external := by
    rintro q (slot | page | tab)
    · rw [call.call.result]
      exact SysTransition.callSlot hw entry.src.user.cpu.conditions.precise e (sig k) n ip v q slot
    · exact entry.log.frame q (.inr (.inr (.inl page.1)))
    · exact entry.log.frame q (.inr (.inl ⟨tab.1,Nat.lt_of_lt_of_le tab.2 (by decide)⟩))
  have first := issued.trans (ProcessFiles.pidReads call.env hw pre v)
  have hi := body.fold (fun _ u => Frame (c6iMetalLayout.slotRange v).contains
    a.cpu.external u.cpu.external) (Frame.refl _) fun _ _ _ _ old _ hit =>
      old.trans (save_slot call.env hw hit v)
  have desc := body.fold (fun _ u => UserRun.TableFrame a u) (Frame.refl _)
    fun _ _ _ _ old _ hit => old.trans hit.descriptors
  rintro q (slot | page | tab)
  · exact (hi q slot).trans (first q (.inl slot))
  · have tbl := page.1
    unfold BootPT.area at tbl
    refine src.frame q ⟨Inputs.tables page.1,?_,?_⟩
    · unfold OutsideCall OutsideTF Window
      rw [procTF_nat]
      omega
    · rintro (stack | fx)
      · unfold Window at stack
        omega
      · have := SysTransition.region_nat i fx
        omega
  · exact (desc.fields q tab).trans (first q (.inr (.inr tab)))

theorem refusedCopyReady (entry : PhysicalEntry LiveQueueVisits w e sig b k i)
    (call : IssuedCall w e sig b k i n ip)
    (src : ForkCopyFrom w e sig b k i ip h x c t f)
    (cspan : Span e sig (CopyTameTick w e sig b i c) t f l d) (lt : t < l)
    (sel : Selected w e i d) (dma : FlowCert.DmaBacked d.cpu.external) (dd : DataKept f d)
    (live : ForkLive w (view x).regs i c (view f) (view d))
    (bad : ¬ Direct.UserImage.acceptable (copyRam f.cpu.external) i c) :
    RunGuardCold.AnswerReady w e sig b (UserResources w) i Direct.UserImage.noMem l d ∧
    Frame (ForkNM i) (traceWith e sig b k).cpu.external d.cpu.external ∧
    AnswerWords i (view (traceWith e sig b (k+1))) Direct.UserImage.noMem d.cpu.external := by
  have hw := entry.here.boot.1
  obtain ⟨⟨k',a,pre,ent,hspan⟩,fa⟩ := src.entry
  obtain ⟨l0,d0,sspan,pspan⟩ := src.route
  have scanned := hspan.trans sspan
  have bodyF : Span e sig (RunGuardCold.ParkTick w e sig b) k' a t f :=
    (scanned.map fun _ _ _ _ _ g => FStep.park hw g).trans
      (pspan.map fun _ _ _ _ edge g => g.park call.env hw edge b)
  obtain ⟨mem,toM,fromM⟩ := noMemCopyFrame live bad
  have ra := SysTransition.rax_nat i
  have store : Frame (OutsideCall i) mem
      (memStore mem (SysTransition.raxCell i) Direct.UserImage.noMem) := by
    refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
    intro q hq lo hi
    apply hq.1
    unfold Window
    rw [procTF_nat]
    omega
  have fr : Frame (ForkNM i) (traceWith e sig b k).cpu.external d.cpu.external :=
    fun q hq => ((fromM q hq.1).trans (store q hq.2.1)).trans
      ((toM q ⟨hq.1,fun hw => hq.2.2 (.inl (by unfold Window at *; omega))⟩).trans (src.frame q hq))
  have saved : ∀ u, u < 22 → WordAt mem (cell (procTF i) u)
      (trapWord (view (traceWith e sig b (k+1))).regs u) := by
    intro u hu
    apply (src.words u hu).frame toM
    intro q hq
    have tf := procTF_nat i
    have atT : (cell (procTF i) u).toNat = (procTF i).toNat + 8*u :=
      addr_sum _ _ (by omega)
    have at2 : (cell (procTF i) u + BitVec.ofNat 64 q).toNat =
        (cell (procTF i) u).toNat + q := addr_sum _ _ (by omega)
    have := i.isLt
    refine ⟨Workspace.input (.inl ⟨by omega,by omega⟩),?_⟩
    unfold Window
    omega
  have words := (SysTransition.answer_write saved Direct.UserImage.noMem).transfer fromM
  have fx : FxState.ValidSlot d.cpu.external i := by
    apply src.copy.valid.frame
    intro q hq
    have r := SysTransition.region_nat i hq
    have inp : Inputs q := Workspace.input (.inl ⟨by have := i.isLt; omega,by omega⟩)
    refine (fromM q inp).trans ((store q ?_).trans (toM q ⟨inp,?_⟩))
    · unfold OutsideCall OutsideTF Window
      rw [procTF_nat]
      omega
    · unfold Window
      omega
  have prior : UserRun.Prior sig l d := by
    have hit := cspan.fold (fun u z => u = t ∨ UserRun.Prior sig u z) (.inl rfl)
      fun _ _ _ _ _ _ g => .inr (SlotModel.HighCert.KernelSecure.prior ⟨g.1.1.1,g.1.1.2.1.1.1⟩)
    rcases hit with eq | pr
    · omega
    · exact pr
  have mxD : FxState.ValidMXCSR d.cpu.MXCSR := by
    have keep := cspan.fold (fun _ z => FxState.ValidMXCSR f.cpu.MXCSR →
        FxState.ValidMXCSR z.cpu.MXCSR) id
      fun _ _ _ _ prev _ g okF => by
        have v := prev okF
        first
        | (rw [g.1.1.2.2.2]; exact v)
        | (rw [← g.1.1.2.2.2]; exact v)
    apply keep
    rw [src.mx]
    exact fa.conditions.mxcsr
  have descAD : UserRun.TableFrame a d := by
    have one := (scanned.fold (fun _ z => UserRun.TableFrame a z) (Frame.refl _)
      fun _ _ _ _ prev edge g => prev.trans
        (UserRun.TableFrame.block (.snoc (.zero _ _) edge g.altered.kernel)))
    have two := pspan.fold (fun _ z => UserRun.TableFrame a z) one
      fun _ _ _ _ prev edge g => prev.trans (by
        rcases g with g | g
        · exact UserRun.TableFrame.block (.snoc (.zero _ _) edge g.altered.kernel)
        · exact g.1.1.descriptors)
    exact cspan.fold (fun _ z => UserRun.TableFrame a z) two
      fun _ _ _ _ prev _ g => prev.trans (SlotModel.HighCert.KernelTrace.descriptors g.1.1.1)
  have body : Span e sig (RunGuardCold.ParkTick w e sig b) k' a l d :=
    bodyF.trans (cspan.map fun _ _ _ _ _ g => CopyTameTick.park hw g)
  have kle : k+1 ≤ k' := spanLe pre
  have tle : k' ≤ t := spanLe bodyF
  have data := (src.data.trans dd).ordinary fa.ordinary
  have ready := noMemReady (cost := 1) entry.here entry.src entry.log call pre ent body (by decide)
    (by omega) fr sel data live.schedule words fx prior mxD dma descAD
  exact ⟨ready.1,fr,words⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
