import Kernel.Proofs.ProcessPipeCallReadVisit
import Kernel.Proofs.ProcessPipeCallJournalRows

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open Kernel.Proofs.Direct.PrepCopy hiding Copied
open Kernel.Proofs.Direct.SlotModel
open Kernel.Proofs.Direct.SlotModel.SysTransition (ReadInProgress ReadPhase ReadCursor)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop} {K : Addr → Prop}
  {b start : PlatformState} {s : TraceStates} {k j u r l n d : Nat} {p : Rings.Pipe}
  {i : Fin 16} {sp ret : Addr} {x y : View} {o : StepObs}

private theorem returnedBytes
    (h : ReadInProgress C K w e sig b start i (row p) sp ret u x
      (k+d) (s (k+d)) (s (k+d+1)) o)
    (st : SysRead.Stack sp) (args : Arguments s j x)
    (tree : UserState.Tree x.ram i)
    (tick : ProcessRings.Tick s k d p) (inv : ProcessRings.Inv s k (d+1) p)
    (live : Rings.live s k p (d+1)) (ne : Rings.count s (k+d+1) p ≠ Rings.count s (k+d) p)
    (bytes : ReadBytes i (row p) x (SysRead.amount x (row p)) (s l).cpu.external)
    (tables : Frame (c6iMetalLayout.slotTables i).contains x.ram (s l).cpu.external) :
    BytesAt (s l) i (s j).cpu.GPR[6].toNat (popped s k d p (SysRead.amount x (row p))) := by
  have front := ((h.measured st).front tick inv live ne (Nat.min_le_left _ _)
    (SysRead.amount_le _ _)).2.1
  obtain ⟨_,_,_,_,_,cur,rdy,saved,_⟩ := h
  obtain ⟨_,_,ring⟩ := consumeAtCut (p := p) (C := True)
    (K := fun _ => False) (J := fun _ _ => False) st rdy.frame cur (.zero _ _) rdy.bytes
  refine readAtMod bytes front (ring.trans (saved.mono ?_)) args.ptr tree tables
  intro q hq
  have data := Pipe.data_nat (row p)
  have head := Pipe.head_nat (row p)
  right
  unfold Window at hq
  unfold FsRun.Records Window
  omega

private theorem returnedFrame (hw : valid w)
    (tree : UserState.Tree (s j).cpu.external i) (args : Arguments s j (view (s u)))
    (pre : Frame (UserState.Reads i) (s j).cpu.external (s u).cpu.external)
    (post : Frame (UserState.Reads i) (s r).cpu.external (s l).cpu.external)
    (st : SysRead.Stack sp)
    (path : Span e sig (ReadPhase C K w e sig b start i (row p) sp ret u (view (s u)))
      u (s u) r (s r))
    (out : SysRead.Post i sp ret (view (s u)) y)
    (stable : Frame (Resume.StableByte w) y.ram (s r).cpu.external) :
    ProcessView.Frame i (s j) (s l) (Buffer (s j) i (s j).cpu.GPR[6].toNat
      (SysRead.amount (view (s u)) (row p))) := by
  have code := ReadPhase.code path
  rw [← args.ptr]
  exact readMemory (u := s j) (a := s u) (c := s r) (z := s l)
    (va := (view (s u)).regs[2]) (n := SysRead.amount (view (s u)) (row p))
    (D := fun _ => False) (K := fun _ _ _ _ => True) (j := u) (t := r) (sig := sig) (e := e)
    hw tree pre st code out stable post

theorem readResult (hw : valid w)
    (obs : Observed s k n) (live : Rings.live s k p (r-k))
    (first : k ≤ j) (before : j < u) (ran : u ≤ r) (done : r ≤ l) (limit : l ≤ k+n)
    (call : Call pin s i j) (ep : Endpoint s i j p false) (number : nr s j = scalar false)
    (role : i = owner p false) (next : Next s i j l)
    (id : ∀ t, u ≤ t → t < r → pid s t i = pid s j i)
    (st : SysRead.Stack sp) (args : Arguments s j (view (s u)))
    (tree : UserState.Tree (s j).cpu.external i)
    (pre : Frame (UserState.Reads i) (s j).cpu.external (s u).cpu.external)
    (post : Frame (UserState.Reads i) (s r).cpu.external (s l).cpu.external)
    (path : Span e sig (ReadPhase C K w e sig b start i (row p) sp ret u (view (s u)))
      u (s u) r (s r))
    (edges : ∀ t, u ≤ t → t < r → Rings.count s (t+1) p ≠ Rings.count s t p →
      ∃ o, ReadInProgress C K w e sig b start i (row p) sp ret u (view (s u)) t (s t) (s (t+1)) o)
    (cur : ReadCursor w e sig b start r y (s r))
    (out : SysRead.Post i sp ret (view (s u)) y)
    (piped : SysRead.Piped i (row p) sp ret (SysRead.amount (view (s u)) (row p)) (view (s u)) y)
    (pos : 0 < SysRead.amount (view (s u)) (row p))
    (bytes : ReadBytes i (row p) (view (s u)) (SysRead.amount (view (s u)) (row p)) y.ram)
    (retained : (s l).cpu.GPR[0] = (s r).cpu.GPR[0]) :
    PipeResult (who s k) pin s k i j l p false := by
  have stbl := cur.atStore.frame
  have records : Frame FsRun.Records (s r).cpu.external y.ram := fun a ha =>
    (cur.atStore.same.mem a (Direct.HighCert.Support.inputs _ (FsRun.Records.input ha))).symm
  have ne : Rings.count s r p ≠ Rings.count s u p := by
    rw [countEq,countEq,← countKeep records]
    have h := (piped.progress (Nat.min_le_left _ _)).2
    unfold SysRead.available at h
    change (Pipe.count y.ram _).toNat = (Pipe.count (s u).cpu.external _).toNat - _ at h
    have enough : SysRead.amount (view (s u)) (row p) ≤
        (Pipe.count (s u).cpu.external (row p)).toNat := Nat.min_le_left _ _
    omega
  obtain ⟨t,lo,hi,_,_,change⟩ := (ReadInProgress.once st edges).locate ran ne
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ t by omega)
  obtain ⟨o,edge⟩ := edges _ lo hi change
  have allocated := ProcessRings.live_mono (show d+1 ≤ r-k by omega) live
  have tick := (obs.ticks d (by omega)).tick p allocated
  have inv := obs.inv (d+1) (by omega) p
  have ctx := tree.frame (usedPages pre)
  obtain ⟨_,hit,copied⟩ := edge.commit st ctx args.len args.ptr tick inv ⟨allocated,Ne.symm change⟩
  refine positiveResult first (by omega) (by omega) call ep number next (id _ lo hi)
    (obs.journal _ (by omega)) role hit copied ?_ ?_ ?_
  · rw [retained]
    change (view (s r)).regs[0].toNat = _
    have := SysRead.amount_le (view (s u)) (row p)
    rw [cur.atStore.same.regs,piped.back.result,bump,addr_nat (by omega),popped,List.length_ofFn]
  · simp only [Bool.false_eq_true,ite_false,popped,List.length_ofFn]
    exact returnedFrame hw tree args pre post st path out stbl
  intro _
  exact returnedBytes edge st args ctx tick inv allocated change
    (readFrame bytes (((UserImage.reads_frame hw stbl i).trans post).mono fun _ hp => .inl hp))
    ((readTables hw st out stbl).trans (readsTables post))

end Kernel.Proofs.Direct.ProcessPipeCall
