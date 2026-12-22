import Kernel.Proofs.ChildCreatePeerAnswer
import Kernel.Proofs.ProcessSwitchImagePathOpen

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
namespace Kernel.Proofs.Direct.ChildCreate
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.KernelObjects.FdPipe (openFile)
open ProcessView (link)
open SlotModel.Schedule (stateWord ParkedBytes HeldBytes)
open SlotModel.FsRecovery.Close (file_fields)
open SlotModel.FsRun.SysOpen (OpenChan OpenMade ChanBytes slotKeptN slotChan rowKept rowChan chanPipe)
open FsRun (number Balanced slot_read active_refs)
variable {m n : Ram} {p i q : Fin 16} {d f : Fin 32} {k : Fin 128} {wr : Bool}
  {x y : PlatformState}

theorem cellDescription : Cell m i f q wr ↔
    ∃ j : Fin 128, number m i f = j.val + 1 ∧
      (openFile m j).kind = (if wr then 4 else 3) ∧ (openFile m j).obj = q.val := by
  unfold Cell
  apply exists_congr
  intro j
  have h := file_fields m j (idx := j.val + 1) rfl
  unfold FsRun.fileKind FsRun.object at h
  rw [Nat.add_sub_cancel] at h
  rw [h.1,h.2]

theorem Exclusive.byCells (old : Exclusive x q)
    (before : Balanced x.cpu.external) (after : Balanced y.cpu.external)
    (header : ∀ off, off ≤ 16 → field y.cpu.external q off = field x.cpu.external q off)
    (cells : ∀ i f wr, Cell y.cpu.external i f q wr ↔ Cell x.cpu.external i f q wr) :
    Exclusive y q := by
  have same (i : Fin 16) (fd : Nat) (wr : Bool) :
      Binding y i fd q wr ↔ Binding x i fd q wr := by
    constructor
    · intro b
      obtain ⟨f,rfl,c⟩ := b.cell
      exact Cell.binding before ((cells i f wr).mp c)
    intro b
    obtain ⟨f,rfl,c⟩ := b.cell
    exact Cell.binding after ((cells i f wr).mpr c)
  exact ⟨(header 0 (by decide)).trans old.live,(header 12 (by decide)).trans old.head,
    (header 16 (by decide)).trans old.count,(same 1 2 false).mpr old.reader,
    (same 1 3 true).mpr old.writer,fun i fd wr b => old.only i fd wr ((same i fd wr).mp b)⟩

private theorem openSlot (mk : OpenMade p d k m n) (ne : ¬ (i = p ∧ f = d)) :
    number n i f = number m i f := by
  have apart : i.val ≠ p.val ∨ f.val ≠ d.val := by
    by_cases h : i = p
    · exact .inr fun eq => ne ⟨h,Fin.ext eq⟩
    exact .inl fun eq => h (Fin.ext eq)
  have same := slotKeptN (p := i) mk.frame f (by
    intro r lo hi
    exact ⟨slotChan (p := i) f r lo hi,by unfold Window; omega,by unfold Window; omega⟩)
  rw [slot_read,slot_read] at same
  exact same

private theorem openRow (mk : OpenMade p d k m n) {j : Fin 128} (ne : j ≠ k) :
    openFile n j = openFile m j := by
  have apart : j.val ≠ k.val := fun eq => ne (Fin.ext eq)
  apply rowKept mk.frame
  intro r lo hi
  exact ⟨rowChan j r lo hi,by unfold Window; omega,by unfold Window; omega⟩

private theorem openCell (bal : Balanced m) (change : OpenChan p m n) :
    Cell n i f q wr ↔ Cell m i f q wr := by
  rw [cellDescription,cellDescription]
  rcases change with fr | ⟨d,k,mk⟩
  · have same := slotKeptN (p := i) fr f (slotChan (p := i) f)
    rw [slot_read,slot_read] at same
    apply exists_congr
    intro j
    have num : number n i f = number m i f := same
    rw [num,rowKept fr j (rowChan j)]
  constructor
  · rintro ⟨j,idx,kind,obj⟩
    have ne : j ≠ k := by
      rintro rfl
      cases wr
      · exact mk.kind.1 kind
      · exact mk.kind.2 kind
    have diff : ¬ (i = p ∧ f = d) := by
      rintro ⟨hi,hf⟩
      subst p
      subst d
      have now : number n i f = k.val + 1 := (slot_read _ i f).symm.trans mk.slot
      exact ne (Fin.ext (Nat.succ.inj (idx.symm.trans now)))
    rw [openSlot mk diff] at idx
    rw [openRow mk ne] at kind obj
    exact ⟨j,idx,kind,obj⟩
  rintro ⟨j,idx,kind,obj⟩
  have used := active_refs bal (i := i) (fd := f) (j := j) (by rw [slot_read]; exact idx)
  have ne : j ≠ k := by
    rintro rfl
    exact used mk.free
  have diff : ¬ (i = p ∧ f = d) := by
    rintro ⟨hi,hf⟩
    subst p
    subst d
    have z : number m i f = 0 := (slot_read _ i f).symm.trans mk.fresh
    exact Nat.succ_ne_zero _ (idx.symm.trans z)
  refine ⟨j,(openSlot mk diff).trans idx,?_⟩
  rw [openRow mk ne]
  exact ⟨kind,obj⟩

private theorem openHeader (change : OpenChan p m n) (q : Fin 16) (off : Nat) (ho : off ≤ 16) :
    field n q off = field m q off := by
  have base : (Transport.pipeAddr link q.val).toNat = 0x212960 + 4120*q.val :=
    FsRun.pipe_nat q.isLt
  have fr : Frame (Window (0x212960 + 4120*q.val) 20) m n := by
    have area {r : Addr} (hr : Window (0x212960 + 4120*q.val) 20 r) : ChanBytes r := by
      unfold Window at hr
      have := FsRun.pipe_nat q.isLt
      exact (chanPipe q).2.2 r (by omega) (by omega)
    rcases change with same | ⟨d,k,mk⟩
    · exact same.mono fun _ hr => area hr
    apply mk.frame.mono
    intro r hr
    refine ⟨area hr,?_,?_⟩ <;> unfold Window at * <;> omega
  unfold field
  apply congrArg UInt32.toNat
  apply LoaderSpan.word32 fr
  intro j hj
  unfold Window
  have start := addr_sum (Transport.pipeAddr link q.val) off (by omega)
  rw [addr_sum _ j (by omega),start]
  omega

variable [Kernel.Proofs.NetworkConfig]

theorem Exclusive.openVisit {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {d j : Nat} (keep : ApproachExclusive)
    (hb : Booted pin w e b) (cov : CoveredPrefix e sig b j) (lt : d < j)
    (call : ProcessView.Call pin (traceWith e sig b) p d)
    (nr : (traceWith e sig b d).cpu.GPR[0].toNat = 4) (other : p ≠ 1)
    (user : (traceWith e sig b j).cpu.CPL = 3)
    (gap : ∀ u, d < u → u < j → (traceWith e sig b u).cpu.CPL ≠ 3)
    (live : ∀ u, d ≤ u → u ≤ j → Transport.live link (traceWith e sig b u) 1)
    (run : stateWord (traceWith e sig b d).cpu.external 1 = 1)
    (old : Exclusive (traceWith e sig b d) q) :
    stateWord (traceWith e sig b j).cpu.external 1 = 1 ∧ Exclusive (traceWith e sig b j) q := by
  have sim : Refinement.Match e sig b := ProcessBoundary.replay hb
  obtain ⟨ent,_,_,issued⟩ := ProcessBoundary.issued hb (cov.mono lt) call
  have pre := sim.state (cov.mono (Nat.le_of_lt lt))
  have endUser := user
  rw [sim.state cov] at endUser
  rw [pre] at run old nr
  have stop : ProcessSwitch.Path.Stop w e sig b p j := fun step =>
    absurd ((step.priv ent.here.boot.1).symm.trans endUser) (by decide)
  obtain ⟨_,a,_,lo,hi,ready,change,_,_,held⟩ :=
    ProcessSwitch.Path.openAtStop ent issued (BitVec.eq_of_toNat_eq nr) lt stop
  have state : stateWord a.cpu.external 1 = 1 :=
    ((held 1 (Ne.symm other)).load (n := 32) ((ParkedBytes.state 1).mono
      fun _ hp => HeldBytes.ofParked hp)).trans run
  exact Exclusive.throughApproach keep (ProcessSwitch.approachAnswer ready) state lo hi cov
    user gap live (old.byCells ent.src.resources.tables.balanced ready.resources.tables.balanced
      (openHeader change q) (fun _ _ _ => openCell ent.src.resources.tables.balanced change))

end Kernel.Proofs.Direct.ChildCreate
