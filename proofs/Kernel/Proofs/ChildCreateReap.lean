import Kernel.Proofs.ChildCreateRejected
import Kernel.Proofs.RunGuardPhysicalReclaimEndpoint
import Kernel.Proofs.FsSyscallReleaseSpan
import Kernel.Proofs.FsRunReply

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 580000
set_option pp.structureInstances false
namespace Kernel.Proofs.Direct.ChildCreate
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.Execution (SignalSchedule)
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.FdPipe.Linked
open SlotModel.FsRecovery.Close
open SlotModel.FaultDispatch (ExitStack)
open FsRun (TableBytes RuntimeTables)

variable {m n r : Ram} {i p : Fin 16} {j : Fin 128} {d : Fin 32}
  {s bp bx a ret : Addr} {words off : Nat} {execOnly : Bool}

def Cursors (m n : Ram) : Prop :=
  ∀ q : Fin 16, (pipeHeader n q).used = 1 →
    (pipeHeader m q).used = 1 ∧ (pipeHeader n q).head = (pipeHeader m q).head ∧
      (pipeHeader n q).count = (pipeHeader m q).count

omit [Kernel.Proofs.NetworkConfig] in
theorem Cursors.trans (h : Cursors m n) (g : Cursors n r) : Cursors m r := by
  intro q live
  obtain ⟨mid,a,b⟩ := g q live
  obtain ⟨old,c,d⟩ := h q mid
  exact ⟨old,a.trans c,b.trans d⟩

omit [Kernel.Proofs.NetworkConfig] in
private theorem Cursors.ofWords (h : ∀ (q : Fin 16) k, (k = 0 ∨ k = 12 ∨ k = 16) →
    (pipeHeader n q).used = 1 → count n q.val k = count m q.val k) : Cursors m n := by
  intro q live
  have eq := congrArg BitVec.toNat (h q 0 (.inl rfl) live)
  exact ⟨eq.symm.trans live,congrArg BitVec.toNat (h q 12 (.inr (.inl rfl)) live),
    congrArg BitVec.toNat (h q 16 (.inr (.inr rfl)) live)⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Cursors.objects (h : Frame ObjectArea m n) : Cursors m n := by
  apply Cursors.ofWords
  intro q k small _
  have := pipeField_toNat (i := q.val) (off := k) (by omega)
  apply h.load
  exact ⟨by omega,by omega,fun _ _ _ => ⟨by omega,by omega⟩⟩

omit [Kernel.Proofs.NetworkConfig] in
private theorem Cursors.pipe (m : Ram) (p : Fin 16) (ho : off = 4 ∨ off = 8) :
    Cursors m (pipeMemory m p.val off) := by
  apply Cursors.ofWords
  intro q k small live
  have pos := pipeField_toNat (i := q.val) (off := k) (by omega)
  by_cases eq : q = p
  · subst q
    have target := pipeField_toNat (i := p.val) (off := off) (by omega)
    by_cases empty : emptyAfter m p.val off
    · simp only [pipeMemory,ite_eq_left empty] at live
      have dead := congrArg BitVec.toNat (reset_used (reduce m p.val off) p)
      exact (Nat.zero_ne_one (dead.symm.trans live)).elim
    simp only [pipeMemory,ite_eq_right empty]
    exact load_apart _ (by omega) (by omega) (by omega)
  have diff : q.val ≠ p.val := fun e => eq (Fin.ext e)
  apply (pipe_frame m p.isLt ho).memLoad_eq
  refine ⟨by omega,?_⟩
  simp only [pipeWrites,List.mem_singleton]
  rintro w rfl
  dsimp only
  omega

omit [Kernel.Proofs.NetworkConfig] in
private theorem Cursors.released {v o : BitVec 32} (h : Released m s bp v o words n)
    (st : Room s 16) : Cursors m n := by
  cases h with
  | pipe off which hp ram =>
    rw [ram]
    exact Cursors.pipe m ⟨o.toNat,hp⟩ (by rcases which with h | h <;> omega)
  | inode _ hi _ e =>
    apply Cursors.ofWords
    intro q k small _
    have := pipeField_toNat (i := q.val) (off := k) (by omega)
    unfold count
    refine (inode_frame hi st e).load_below (by decide : 0x222ae0 ≤ 2^64) ?_ (by omega)
    have := (st.inode (by decide)).prev
    have := ((Room.next (n := 8) st).inode (by decide)).prev
    have := KernelObjects.Ramfs.inodeAddr_bounds hi
    have := refsOffset hi
    unfold Room at st
    simp only [inodeWrites,List.mem_cons,List.mem_nil_iff,or_false]
    rintro w (rfl|rfl|rfl|rfl|rfl) <;> simp only [SymbolRegions.blkBitmapRegion] <;> omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Cursors.put (h : PutEffect m s bp bx j words n) (st : Room s 40) :
    Cursors m n := by
  have dec : Cursors m (decremented m j) := by
    apply Cursors.ofWords
    intro q k small _
    have := fileField_toNat (i := j.val) (off := 0) (by omega)
    have := pipeField_toNat (i := q.val) (off := k) (by omega)
    exact load_apart _ (by omega) (by omega) (by omega)
  cases h with
  | shared _ _ ram => rw [ram]; exact dec
  | last _ mid effect ram =>
    have saved : Cursors (decremented m j) (pushed m s bp bx j) := by
      apply Cursors.ofWords
      intro q k small _
      have := pipeField_toNat (i := q.val) (off := k) (by omega)
      exact save3_load st (by decide) (by omega)
    rw [ram]
    apply ((dec.trans saved).trans (Cursors.released effect st.after3)).trans
    apply Cursors.ofWords
    intro q k small _
    have := fileField_toNat (i := j.val) (off := 4) (by omega)
    have := pipeField_toNat (i := q.val) (off := k) (by omega)
    exact load_apart _ (by omega) (by omega) (by omega)

omit [Kernel.Proofs.NetworkConfig] in
private theorem Cursors.cell (h : CellEffect m execOnly s bp i d words n) (st : Room s 48) :
    Cursors m n := by
  cases h with
  | kept _ => exact fun _ h => ⟨h,rfl,rfl⟩
  | empty _ _ => exact Cursors.objects (clear_objects m i d)
  | put _ _ effect =>
    exact (Cursors.objects (putEntry_objects st m i d (backPc execOnly))).trans
      (Cursors.put effect (Room.next (n := 40) st))

omit [Kernel.Proofs.NetworkConfig] in
theorem Cursors.sweep {k : Nat} (h : Sweep m execOnly s bp i words k n) (st : Room s 48) :
    Cursors m n := by
  induction h with
  | zero => exact fun _ h => ⟨h,rfl,rfl⟩
  | step _ _ effect ih => exact ih.trans (Cursors.cell effect st)

omit [Kernel.Proofs.NetworkConfig] in
private theorem Cursors.files (h : Frame Registry.fileBytes m n) : Cursors m n := by
  intro q live
  rw [(FsRun.file_headers h).2 q] at live ⊢
  exact ⟨live,rfl,rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Cursors.tables (h : Frame TableBytes m n) : Cursors m n := by
  intro q live
  rw [TableBytes.header h] at live ⊢
  exact ⟨live,rfl,rfl⟩

open SlotModel.ProcessRun (exit_room exit_below closeRam close_frame dropCwd drop_frame OrphanEntry)
open SlotModel.SysTransition (AtBadExit)
open SlotModel.ProcessRun.Orphan (result result_fixed fixed)
open RunGuardCold (RejectedPick TrapFailure TrapReaped)

omit [Kernel.Proofs.NetworkConfig] in
theorem Cursors.exit {x z : View} (h : SlotModel.ProcessRun.Released x i a ret z)
    (ha : ExitStack a) : Cursors x.ram z.ram := by
  obtain ⟨y,hc,small,hd⟩ := h.trace
  have st := Room.next (n := 72) (exit_room ha)
  have := exit_below ha
  have := ha.lo
  have := ha.hi
  have pre : Cursors x.ram (closeRam x a) :=
    Cursors.files ((close_frame ha x).mono fun p hp => by
      have := Registry.file_bounds hp
      unfold Window
      omega)
  have sweep : Cursors (closeRam x a) y.ram :=
    (Cursors.objects (saved_three_objects st _ _ _ _)).trans (Cursors.sweep hc.effect.sweep st.loop)
  have dropped : Frame Registry.fileBytes y.ram (dropCwd y.ram i a) := by
    apply (drop_frame (exit_room ha) small).mono
    intro p hp
    have fb := Registry.file_bounds hp
    refine ⟨?_,?_,?_⟩
    · intro win
      unfold Window at win
      rcases hp with ⟨q,fd⟩ | ⟨lo,hi⟩
      · have := q.isLt
        unfold Window at fd
        by_cases same : q.val = i.val
        · omega
        · have := i.isLt
          rcases Nat.lt_or_gt_of_ne same with lt | gt <;> omega
      · omega
    · unfold Window; omega
    · unfold Window; omega
  have walked : Frame Registry.fileBytes (dropCwd y.ram i a) z.ram := by
    apply (hd.effect.frame small (st.inode (by decide))).mono
    intro p hp
    have fb := Registry.file_bounds hp
    have p8 := (st.inode (by decide)).prev
    exact ⟨.inl (by omega),.inl fb.2⟩
  exact (pre.trans sweep).trans (Cursors.files (dropped.trans walked))

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k l t : Nat}
  {x y z u f b : PlatformState}

omit [Kernel.Proofs.NetworkConfig] in
private theorem Cursors.rejected {v : View} (bad : AtBadExit i ret (view x) v)
    (hit : Matches v (view y)) : Cursors x.cpu.external y.cpu.external := by
  obtain ⟨_,_,restore,failed,call⟩ := bad.called
  have stack := call.frame
  rw [failed.ram] at stack
  apply Cursors.tables
  intro q hp
  have upper := hp.records.2
  have away : ¬ Window 0x123ff28 40 q := by unfold Window; omega
  exact (hit.mem q hp.records.input).trans ((stack q away).trans (restore.frame q (hp.restore i)))

private theorem Cursors.cleanup (ha : ExitStack a) (entry : OrphanEntry w e i a ret y z) :
    Cursors y.cpu.external z.cpu.external ∧ Retains y.cpu.external z.cpu.external := by
  obtain ⟨_,start,clean⟩ := entry.cleanup
  obtain ⟨mid,rel,mt⟩ := start.release
  suffices post : Frame TableBytes mid.ram z.cpu.external from
    ⟨(Cursors.exit rel ha).trans (Cursors.tables post),(rel.retains ha).trans (Retains.of_frame post)⟩
  refine Frame.trans (mt.mem.mono (Q := TableBytes) fun _ hp => hp.records.input)
    (clean.effect.frame.mono ?_)
  intro p hp
  have owner : p.toNat < 0x20d010 ∨ 0x20d210 ≤ p.toNat := by
    rcases hp with (h | h) | ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩
    all_goals first | omega | (unfold Window at h; omega)
  have high := hp.records.2
  have sep := hp.away i
  have := ha.lo
  have := ha.bottom
  have := UserMap.count_nat i
  have := (SlotInit.bounds i 3 (by decide)).1
  refine ⟨hp.records.input,?_⟩
  unfold UserMap.leaves Window
  omega

theorem Cursors.fromExit {code : BitVec 32} (ha : ExitStack a)
    (entry : OrphanEntry w e i a ret y z)
    (mem : Frame Inputs (result z.cpu.external i code) u.cpu.external)
    (pop : Frame Inputs u.cpu.external f.cpu.external) :
    Cursors y.cpu.external f.cpu.external ∧ ∀ v, v ≠ i → Survives y f v := by
  obtain ⟨pre,held⟩ := Cursors.cleanup ha entry
  suffices after : Frame TableBytes z.cpu.external f.cpu.external from
    ⟨pre.trans (Cursors.tables after),fun v ne =>
      ⟨((RunGuardCold.ReapTables.orphan ha entry).other v ne).trans
        (after.mono fun _ hp => .inr (.inl ⟨v,hp⟩)),held.trans (Retains.of_frame after)⟩⟩
  refine Frame.trans ((result_fixed z.cpu.external i code).mono ?_)
    ((mem.trans pop).mono fun _ hp => hp.records.input)
  intro p hp
  unfold fixed
  constructor
  · intro t
    have := hp.away t
    unfold Window
    omega
  have := hp.away i
  unfold Window
  omega

private theorem Cursors.saved (h : RejectedPick w e sig b i ret k x t l y) :
    Cursors x.cpu.external y.cpu.external := by
  obtain ⟨_,_,_,_,u,orphan,_,_,_,_,mem,pop,_⟩ := h.history
  obtain ⟨_,a,_,_,ex,_,_,_,_,entry,_⟩ := orphan.history
  obtain ⟨_,bad,hit⟩ := ex.restore
  exact (Cursors.rejected (x := x) (y := a) bad hit).trans
    (Cursors.fromExit (u := u) (f := y) ⟨by decide,by decide⟩ entry mem pop).1

private theorem Cursors.trap {g : PlatformState} {q : Nat}
    (h : TrapFailure w e sig b x i ret l f t g) (s : TrapReaped w e sig i t g q y) :
    Cursors f.cpu.external y.cpu.external := by
  obtain ⟨_,bad,hit⟩ := h.out
  obtain ⟨_,_,_,u,sweep,_,_,mem,_,_,pop⟩ := s.history
  exact (Cursors.rejected (x := f) (y := g) bad hit.ordinary).trans
    (Cursors.fromExit (u := u) (f := y) ⟨by decide,by decide⟩ sweep.out mem pop).1

omit [Kernel.Proofs.NetworkConfig] in
theorem Cursors.exclusive {q : Fin 16} (h : Cursors x.cpu.external y.cpu.external)
    (surv : Survives x y 1) (before : RuntimeTables w x.cpu.external)
    (after : RuntimeTables w y.cpu.external) (old : Exclusive x q) : Exclusive y q := by
  have same := surv.frame before after
  have reader := (same.binding 2 q false).mpr old.reader
  have live : (pipeHeader y.cpu.external q).used = 1 := by
    obtain ⟨d,_,o,num,kind,obj⟩ := reader.cell
    have active := FsRun.active_refs after.balanced (i := 1) (fd := d) (j := o)
      (by rw [FsRun.slot_read]; exact num)
    obtain ⟨tag,row⟩ := file_fields y.cpu.external o (idx := o.val+1) rfl
    exact after.ends.holds active (.inl (tag.trans kind)) (row.trans obj)
  obtain ⟨_,head,countEq⟩ := h q live
  refine ⟨(field_used _ q).trans live,?_,?_,reader,
    (same.binding 3 q true).mpr old.writer,?_⟩
  · rw [field_head,head,← field_head]
    exact old.head
  · rw [field_count,countEq,← field_count]
    exact old.count
  intro v fd wr held
  obtain ⟨d,rfl,o,num,kind,obj⟩ := held.cell
  have nz : FsRun.number y.cpu.external v d ≠ 0 := by rw [num]; exact Nat.succ_ne_zero _
  have idx := (congrArg UInt16.toNat (surv.2.slot v d nz).1).symm.trans num
  have saved := surv.2.description after nz
  rw [num] at saved
  exact old.only v d.val wr (Cell.binding (f := d) before.balanced
    ⟨o,idx,saved.1.trans kind,saved.2.trans obj⟩)

theorem rejectExclusive (cells : RejectionCells) (q : Fin 16) :
    RejectKeeps 1 (fun x => Exclusive x q) := by
  constructor
  · intro w e sig b i ret k x t l y pick ne before after old
    exact (Cursors.saved pick).exclusive (cells.saved pick ne) before after old
  intro w e sig b x i ret l f t g r d fail out ne before after old
  exact (Cursors.trap fail out).exclusive (cells.trap fail out ne) before after old

end Kernel.Proofs.Direct.ChildCreate
