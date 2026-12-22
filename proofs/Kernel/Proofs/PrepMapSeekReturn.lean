import Kernel.Proofs.PrepMapSeekEntry
import Kernel.Proofs.PrepMapSeekStore

namespace Kernel.Proofs.Direct.SlotModel.SysSeek
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.Schedule (procTF procTF_nat cell)
open Kernel.Proofs.Direct.FsRun (TableBytes SameChannels)
open Kernel.Proofs.KernelObjects.Ramfs (ofileAddr ofileAddr_bounds)
open DwordCompare.Write (position setPosition positionSet offsetFrame outsideOffset)
open SysRead.Secure (dispatchBytes procBytes)
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtSchedule GuardBytes AtDispatchEntry ScheduledAnswer Reply
  stateCell state_nat raxCell rax_field trapWord AnswerWords answer_write)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 350000

variable {i : Fin 16} {j k t : Nat} {ip p : Addr} {m r : Ram}
  {x y z u : View} {a b c d : PlatformState} {w : InitialWorld} {e : PlatformEnv}
  {sig : SignalSchedule} {q : Decision}

def Decision.update (q : Decision) (m : Ram) : Ram :=
  match q.write with
  | some f => setPosition m f q.result
  | none => m

theorem Decision.transfer (q : Decision) {P : Addr → Prop} (fr : Frame P m r) :
    Frame P (q.update m) (q.update r) := by
  unfold update
  cases q.write with
  | none => exact fr
  | some f => exact fr.storeBoth (ofileAddr f.val + 16) q.result

theorem Decision.fields (q : Decision) (m : Ram) : Frame TableBytes m (q.update m) := by
  unfold update
  cases q.write with
  | none => exact Frame.refl _
  | some f => exact (offsetFrame f m _).mono fun _ => outsideOffset.tables f

theorem Decision.outside (q : Decision) (m : Ram) :
    Frame (fun p => p.toNat < 0x211d60 ∨ 0x212960 ≤ p.toNat) m (q.update m) := by
  unfold update
  cases q.write with
  | none => exact Frame.refl _
  | some f =>
    apply (offsetFrame f m _).mono
    intro p hp
    have := ofileAddr_bounds f.isLt
    unfold Window
    omega

structure Returned (y : View) (q : Decision) (z : View) : Prop where
  pc : z.pc = 0x200cae
  sp : z.regs[4] = 0x123ff20
  ax : z.regs[0] = q.result
  keep : KeepsRegs [0,1,4,6,7,8] y.regs z.regs
  frame : Frame dispatchBytes (q.update y.ram) z.ram

theorem Returned.process (h : Returned y q z) : Frame procBytes y.ram z.ram := by
  refine ((q.outside y.ram).mono ?_).trans (h.frame.mono ?_)
  · exact fun _ hp => .inl hp.2
  · intro p hp
    unfold procBytes at hp
    exact SysRead.Secure.dispatch_records ⟨by omega,by omega⟩

theorem Returned.top (h : Returned y q z) :
    memLoad z.ram 0x123ff48 64 = memLoad y.ram 0x123ff48 64 := by
  refine (h.frame.load (n := 64) ?_).trans ((q.outside y.ram).load ?_)
  · have area : Inside Inputs 0x123ff48 8 := by direct_bounds
    refine ⟨area.1,area.2.1,?_⟩
    intro p lo hi
    exact ⟨area.2.2 _ lo hi,fun hit => (by
      unfold Window at hit
      simp only [BitVec.reduceToNat] at lo
      omega)⟩
  · exact ⟨by decide,by decide,fun _ lo _ => .inr (Nat.le_trans (by decide) lo)⟩

theorem Returned.saved (h : Returned y q z) (start : Entry i x y) :
    ∀ n, n < 22 → WordAt z.ram (cell (procTF i) n) (trapWord x.regs n) := by
  have area : Inside procBytes (procTF i) 176 := by
    unfold Inside procBytes
    rw [procTF_nat]
    exact ⟨by omega,by omega,by intro p lo hi; omega⟩
  exact fun n hn => (start.words n hn).frame h.process (area.sub (8*n) 8 (by omega)).byte

structure Finished (i : Fin 16) (x : View) (q : Decision) (u : View) : Prop extends AtSchedule u where
  words : AnswerWords i x q.result u.ram
  frame : Frame (preserved i) (q.update x.ram) u.ram

theorem Returned.stored (h : Returned y q z) (start : Entry i x y)
    (atSched : AtSchedule u) (mem : u.ram = memStore z.ram (raxCell i) q.result) :
    Finished i x q u := by
  refine ⟨atSched,?_,?_⟩
  · rw [mem]
    exact answer_write (h.saved start) _
  · rw [mem]
    refine (q.transfer start.frame).trans ((h.frame.mono ?_).trans
      ((storeFrame i _ _).mono fun _ hp => hp.2))
    intro p hp
    exact ⟨hp.1,fun hit => hp.2.2.1 (by unfold Window at hit ⊢; omega)⟩

theorem Finished.transfer (h : Finished i x q z) (mt : Matches z u) : Finished i x q u :=
  ⟨SysRead.Secure.at_schedule h.toAtSchedule mt,h.words.transfer mt.mem,
    h.frame.trans (mt.mem.mono fun _ hp => hp.1)⟩

theorem Finished.fields (h : Finished i x q z) : Frame TableBytes x.ram z.ram :=
  (q.fields _).trans (h.frame.mono fun _ hp => onReads i (.inl hp))

theorem Finished.guards (h : Finished i x q z) : Frame GuardBytes x.ram z.ram := by
  refine ((q.outside _).mono ?_).trans (h.frame.mono fun _ => onGuards i)
  intro p hp
  left
  rcases hp with cur | ⟨v,role⟩
  · unfold Window at cur; omega
  · unfold Window at role; omega

variable [Kernel.Proofs.NetworkConfig]

theorem Finished.answer (h : AtDispatchEntry w e sig b j i ip k c)
    (done : Finished i (view c) q (view d)) (sel : Selected w e i d)
    (data : UserAccess.OrdinaryData d.cpu) :
    ScheduledAnswer w e (traceWith e sig b) j i q.result d := by
  refine ⟨sel,data,done.toAtSchedule,?_,h.origin.guards.trans done.guards⟩
  intro n hn
  have word := done.words n hn
  rw [show (view c).regs = (view (traceWith e sig b (j+1))).regs from h.regs] at word
  exact word

end Kernel.Proofs.Direct.SlotModel.SysSeek
