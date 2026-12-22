import Kernel.Proofs.ProcessRunExecResources
import Kernel.Proofs.FamilyFilesDenied
import Kernel.Proofs.ProcessDescriptorsPid

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.Schedule (procTF procTF_nat cell)
open Kernel.Proofs.Direct.SlotModel.SysTransition (Origin Fresh AtSchedule AnswerWords OutsideCall
  GuardBytes stateCell state_field raxCell rax_nat answer_write Reply IssuedCall PidStep
  ScheduledAnswer AnswerAt AtDispatchEntry slotNum)
open Kernel.Proofs.Direct.SlotModel.Schedule (modeAddr mode_nat mode_inside HeldBytes)
open Direct.Schedule (OutsideTF)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000
set_option pp.structureInstances false

def Scratch (p : Addr) : Prop := Window 0x1220000 0x1ff18 p ∨ Window 0x629300 0x140 p

def outsideFiles (i : Fin 16) (p : Addr) : Prop := OutsideCall i p ∧ ¬ Scratch p

omit [Kernel.Proofs.NetworkConfig] in
theorem guard_outside_files {p : Addr} (hp : GuardBytes p) (i : Fin 16) : outsideFiles i p := by
  refine ⟨hp.outside i,?_⟩
  intro sc
  rcases hp with cur | ⟨_,role⟩ <;> rcases sc with a | a <;> unfold Window at * <;> omega

structure FileRefused (y : View) (r : Addr) (z : View) : Prop where
  pc : z.pc = 0x200cae
  sp : z.regs[4] = 0x123ff20
  value : z.regs[0] = r
  bx : z.regs[3] = y.regs[3]
  stride : z.regs[15] = y.regs[15]
  frame : Frame (fun q => ¬ Scratch q) (SysTransition.pushed y) z.ram

structure FileAnswer (i : Fin 16) (x : View) (r : Addr) (v : View) : Prop extends AtSchedule v where
  words : AnswerWords i x r v.ram
  frame : Frame (outsideFiles i) x.ram v.ram

variable {j : Nat} {s : TraceStates} {i : Fin 16} {ip r : Addr} {x y z : View}

theorem FileRefused.schedule (f : Fresh i x y) (o : Origin s j i ip x)
    (h : FileRefused y r z) (nb : r ≠ KernelObjects.Dispatch.kBlock) :
    Proof 14 z (FileAnswer i x r) := by
  have reply : Reply i z := ⟨h.pc,h.sp,h.bx.trans f.bx,h.stride.trans f.stride⟩
  have fr := h.frame
  have outside : Frame (outsideFiles i) x.ram z.ram :=
    fun p hp => (fr p hp.2).trans (f.afterPush.frame p hp.1)
  have role : Frame RoleBytes (s j).cpu.external z.ram :=
    (o.guards.trans (outside.mono fun _ hp => guard_outside_files hp i)).mono fun _ hp => .inr hp
  have state : memLoad z.ram (stateCell i) 32 = 1 := by
    rw [state_field]
    exact (role.load (n := 32) (role_inside i (off := 688) (by decide) (by decide))).trans
      ((field_load (s j) i (off := 688) (by decide)).trans (congrArg UInt32.toBitVec o.runnable))
  have ret : memLoad z.ram 0x123ff48 64 = 0x2070b2 := by
    refine (fr.load (a := 0x123ff48) (n := 64) ?_).trans f.afterPush.ret.read
    unfold Inside Scratch Window
    simp only [BitVec.reduceToNat]
    exact ⟨by decide,by decide,fun _ _ _ => by omega⟩
  apply (SysTransition.History.Safe.Reply.nonblocking reply ret state
    (by rw [h.value]; exact nb)).weaken
  rintro v ⟨sched,eq⟩
  rw [h.value] at eq
  refine ⟨sched,?_,?_⟩
  · rw [eq]
    apply answer_write
    intro t ht
    apply (f.afterPush.words t ht).frame fr
    intro q hq
    have tf := procTF_nat i
    have atT : (cell (procTF i) t).toNat = (procTF i).toNat + 8*t := addr_sum _ _ (by omega)
    unfold Scratch Window
    rw [addr_sum _ _ (by omega)]
    omega
  · rw [eq]
    have ra := rax_nat i
    refine Frame.afterWrite _ _ _ outside (by omega) ?_
    intro p hp lo hi
    apply hp.1.1
    unfold Window
    rw [procTF_nat]
    omega

theorem FileAnswer.serviced {u : View} (h : FileAnswer i x r y) (o : Origin s j i ip x)
    (mt : Matches y u) : AnswerAt s j i x r u := by
  refine ⟨⟨mt.pc.trans h.pc,by rw [mt.regs,h.sp],by rw [mt.regs,h.tf],?_⟩,
    h.words.transfer mt.mem,?_⟩
  · exact (mt.mem.load SysTransition.retInside).trans h.ret
  · exact o.guards.trans ((h.frame.mono fun _ hp => guard_outside_files hp i).trans
      (mt.mem.mono fun _ hp => hp.input))

structure FileVisit (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j n : Nat) (i : Fin 16) (ip r : Addr) (l : Nat) (d : PlatformState) :
    Prop where
  issued : IssuedCall w e sig b j i n ip
  covered : CoveredPrefix e sig b l
  state : traceWith e sig b l = d
  history : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) l d
  result : ScheduledAnswer w e (traceWith e sig b) j i r d
  conditions : UserRun.Conditions w sig l d
  frame : Frame (fun p => outsideFiles i p ∧ Inputs p) (traceWith e sig b j).cpu.external d.cpu.external

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k l n m : Nat}
  {b d : PlatformState}

namespace FileVisit
variable (v : FileVisit w e sig b j n i ip r l d)
include v

theorem current : ramReadU32 d.cpu.external lm.currentSlotAddr = i.val.toUInt32 :=
  (SysTransition.same_current v.result.answer.guards).trans v.issued.start.origin.current

theorem runnable : field d i lm.procStateOff = 1 :=
  (v.result.state i).trans v.issued.start.origin.runnable

theorem currentWord : Schedule.current d.cpu.external = (slotNum i).setWidth 32 := by
  rw [Schedule.current,SysTransition.current_load,v.current]
  exact (by decide +kernel : ∀ u : Fin 16,
    u.val.toUInt32.toBitVec = (slotNum u).setWidth 32) i

theorem owner : Schedule.owner d.cpu.external = Schedule.owner (traceWith e sig b j).cpu.external := by
  apply v.frame.load (n := 32)
  refine ⟨fpuOwner.1,fpuOwner.2.1,?_⟩
  intro p lo hi
  refine ⟨?_,(fpuOwner.2.2 p lo hi).input⟩
  unfold outsideFiles Scratch OutsideCall OutsideTF Window
  rw [procTF_nat]
  simp only [BitVec.reduceToNat] at lo hi
  omega

theorem controlWord (u : Fin 16) (off : Nat) (word : off = 728 ∨ off = 736) :
    memLoad d.cpu.external (fieldAddr u off) 64 =
      memLoad (traceWith e sig b j).cpu.external (fieldAddr u off) 64 := by
  have area := field_workspace u (off := off) (n := 8) (by omega)
  apply v.frame.load
  refine ⟨area.1,area.2.1,?_⟩
  intro p lo hi
  have tf := procTF_nat i
  have iu := u.isLt
  rw [field_nat u (by omega : off ≤ 912)] at lo hi
  refine ⟨?_,Workspace.input (.inl ⟨by omega,by omega⟩)⟩
  unfold outsideFiles Scratch OutsideCall OutsideTF Window
  omega

theorem image (u : Fin 16) :
    Frame (FxState.Save.region u) (traceWith e sig b j).cpu.external d.cpu.external := by
  apply v.frame.mono
  intro p hp
  have rb := FxState.Save.region_bounds u hp
  refine ⟨?_,Workspace.input (.inl ⟨by omega,by omega⟩)⟩
  have tf := procTF_nat i
  have slot := FxState.slot_nat u
  have iu := u.isLt
  unfold FxState.Save.region Window at hp
  unfold outsideFiles Scratch OutsideCall OutsideTF Window
  omega

theorem held (u : Fin 16) (ne : u ≠ i) :
    Frame (HeldBytes u) (traceWith e sig b j).cpu.external d.cpu.external := by
  apply v.frame.mono
  intro p hp
  refine ⟨?_,hp.input⟩
  have diff : u.val ≠ i.val := fun eq => ne (Fin.ext eq)
  have tfi := procTF_nat i
  have tfu := procTF_nat u
  have iu := u.isLt
  unfold HeldBytes BootPT.area Window at hp
  unfold outsideFiles Scratch OutsideCall OutsideTF Window
  omega

theorem modeWord :
    memLoad d.cpu.external (modeAddr i) 32 =
      memLoad (traceWith e sig b j).cpu.external (modeAddr i) 32 := by
  apply v.frame.load (n := 32) (a := modeAddr i)
  refine ⟨(mode_inside i).1,(mode_inside i).2.1,?_⟩
  intro p lo hi
  refine ⟨?_,((mode_inside i).2.2 p lo hi).input⟩
  unfold outsideFiles Scratch OutsideCall OutsideTF Window
  rw [procTF_nat]
  rw [mode_nat] at lo hi
  omega

theorem peerFrame (u : Fin 16) (ne : u ≠ i) :
    Assembly.Slice.PeerFrame u (traceWith e sig b j).cpu.external d.cpu.external :=
  ⟨v.held u ne,v.image u,v.controlWord u⟩

theorem peers (h : Assembly.Slice.PeerState i (traceWith e sig b j)) :
    Assembly.Slice.PeerState i d := by
  refine h.transfer (v.owner.trans h.owned) (v.modeWord.trans h.mode) ?_
    (fun u ne => v.peerFrame u ne)
  refine ⟨(v.controlWord i 728 (.inl rfl)).trans h.active.root,?_,
    h.active.fx.frame (v.image i)⟩
  rw [v.controlWord i 736 (.inr rfl)]
  exact h.active.fsLow

theorem driver :
    Frame Direct.RunService.DriverWord (traceWith e sig b (j+1)).cpu.external d.cpu.external := by
  intro p hp
  have inp := hp.input
  refine (v.frame p ⟨?_,inp⟩).trans (v.issued.call.frame p inp).symm
  have rg := hp.range
  unfold outsideFiles Scratch OutsideCall OutsideTF Window
  rw [procTF_nat]
  omega

theorem commons (hb : Booted pin w e b)
    (src : Assembly.User w e sig b j (traceWith e sig b j) i)
    (chk : UserRun.Checked w e sig b j (traceWith e sig b j) i)
    (reg : Direct.RunService.Registration e sig b j (traceWith e sig b j)) :
    Assembly.Commons w e sig b l d ∧ Direct.RunService.Registration e sig b l d := by
  obtain ⟨svc,tables,roles,channels,files,bal,ends,_⟩ :=
    SlotModel.ProcessRun.exec_interval v.issued hb src chk reg v.history
  exact ⟨⟨roles,channels,files,bal,ends,tables,v.result.selected.memory,
    svc.finish (v.driver.mono fun _ hp => .inl hp),
    ProcessDescriptors.Fixed.pidRegistry v.issued v.history src.system.fixed⟩,svc.registration⟩

theorem records :
    Frame (fun q => FsRun.Records q ∧ OutsideCall i q)
      (traceWith e sig b j).cpu.external d.cpu.external := by
  apply v.frame.mono
  intro q hq
  refine ⟨⟨hq.2,fun sc => ?_⟩,hq.1.input⟩
  have rr := hq.1
  unfold FsRun.Records at rr
  rcases sc with a | a <;> unfold Window at a <;> omega

end FileVisit

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
