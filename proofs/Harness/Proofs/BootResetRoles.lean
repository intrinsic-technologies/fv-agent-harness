import Harness.Proofs.BootReset

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace JobChannel.HTTPS.Agent.Release

open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Low Low.Loop Low.Channel
open Low.Sched (M D R)
open Low.Direct (Flow StackPart Protected)

variable {r : KernelRun} {k l depth : Nat} {root ret sp : Word} {s : Fin 16}

namespace BootReset
open Low.ElfExec

private theorem b2016b0 : Slice 0x2016b0 [0x48, 0x8d, 0x75, 0xd8] := by
  constructor; decide; decide; kernel_rfl
private theorem b2016b4 : Slice 0x2016b4 [0x48, 0x8d, 0x55, 0xc0] := by
  constructor; decide; decide; kernel_rfl
private theorem b2016b8 : Slice 0x2016b8 [0x48, 0x89, 0xdf] := by
  constructor; decide; decide; kernel_rfl
private theorem b2016bb : Slice 0x2016bb [0xe8, 0x10, 0x00, 0x00, 0x00] := by
  constructor; decide; decide; kernel_rfl
private theorem b2016c0 : Slice 0x2016c0 [0x48, 0x83, 0xc4, 0x30] := by
  constructor; decide; decide; kernel_rfl
private theorem b2016c4 : Slice 0x2016c4 [0x5b] := by
  constructor; decide; decide; kernel_rfl
private theorem b2016c5 : Slice 0x2016c5 [0x41, 0x5e] := by
  constructor; decide; decide; kernel_rfl
private theorem b2016c7 : Slice 0x2016c7 [0x5d] := by
  constructor; decide; decide; kernel_rfl
private theorem b2016c8 : Slice 0x2016c8 [0xc3] := by
  constructor; decide; decide; kernel_rfl
private theorem b2081d4 : Slice 0x2081d4 [0x48, 0x85, 0xc0] := by
  constructor; decide; decide; kernel_rfl
private theorem b2081d7 : Slice 0x2081d7 [0x75, 0x09] := by
  constructor; decide; decide; kernel_rfl
private theorem b2081d9 : Slice 0x2081d9 [0x5b] := by
  constructor; decide; decide; kernel_rfl
private theorem b2081da : Slice 0x2081da [0x41, 0x5c] := by
  constructor; decide; decide; kernel_rfl
private theorem b2081dc : Slice 0x2081dc [0x41, 0x5e] := by
  constructor; decide; decide; kernel_rfl
private theorem b2081de : Slice 0x2081de [0x41, 0x5f] := by
  constructor; decide; decide; kernel_rfl
private theorem b2081e0 : Slice 0x2081e0 [0x5d] := by
  constructor; decide; decide; kernel_rfl
private theorem b2081e1 : Slice 0x2081e1 [0xc3] := by
  constructor; decide; decide; kernel_rfl

def resume (s : Fin 16) : Word := if s.val = 0 then 0x208063 else if s.val = 1 then 0x208085 else 0x2080a4

def Saved (m : Ram) (sp : Word) (s : Fin 16) : Prop :=
  ∃ x y z a b c d e : Word, Words m (sp+48) [x,y,z,0x2081d4,a,b,c,d,e,resume s]

structure Site (r : KernelRun) (k : Nat) (root : Word) (s : Fin 16) : Prop where
  dest : Reached r k root 0x2016b0
  role : s.val < 3
  slot : R r k 3 = Roles.procAddr s
  idle : currentWord (M r k) = 0xffffffff
  room : Space (M r k) (R r k 4) 12
  stack : Saved (M r k) (R r k 4) s

structure Call (r : KernelRun) (k : Nat) (root : Word) (s : Fin 16) : Prop where
  entry : Entering r (k+4) root 0x2016d0 0x2016c0 11
  di : R r (k+4) 7 = Roles.procAddr s
  si : R r (k+4) 6 = R r k 5 + (0xd8#8).signExtend 64
  dx : R r (k+4) 2 = R r k 5 + (0xc0#8).signExtend 64
  ptr : R r (k+4) 4 = R r k 4-8
  idle : currentWord (M r (k+4)) ≠ slotWord s
  flow : Flow r k (k+4) (StackPart (R r k 4))

theorem enter (o : Ordinary r) (a : Site r k root s) : Call r k root s := by
  have t0 : Changed r k root 0x2016b4 6 (R r k 5 + (0xd8#8).signExtend 64) :=
    lea64Step o a.dest 0x48 (by decide) 6 (.base 5 (.d8 0xd8)) (by decide) rfl rfl b2016b0
  have t1 : Changed r (k+1) root 0x2016b8 2 (R r (k+1) 5 + (0xc0#8).signExtend 64) :=
    lea64Step o t0.dest 0x48 (by decide) 2 (.base 5 (.d8 0xc0)) (by decide) rfl rfl b2016b4
  have t2 : Changed r (k+2) root 0x2016bb 7 (R r (k+2) 3) :=
    mov64RRStep o t1.dest 0x48 0xdf (by decide) rfl b2016b8
  have st : Flow r k (k+3) (StackPart (R r k 4)) := .plain ((t0.still.trans t1.still).trans t2.still)
  have ptr : R r (k+3) 4 = R r k 4 :=
    (t2.other 4 (by decide)).trans ((t1.other 4 (by decide)).trans (t0.other 4 (by decide)))
  have room := flowSpace st a.room
  have t3 : Pushed r (k+3) root 0x2016d0 (R r k 4-8) 0x2016c0 :=
    call o t2.dest (congrArg (fun x => x-8) ptr) room.fst 0x10 b2016bb (by decide)
  have flow := st.trans (.push t3 (sub8Bound room.fst))
  have stack : Stack r (k+4) 11 [0x2016c0] := by
    apply Stack.start
    · rw [t3.ptr]
      exact flowSpace flow a.room.rest
    · rw [t3.ptr]
      exact ⟨t3.keep t3.entry,t3.top⟩
  refine ⟨⟨t3.dest,stack,by decide⟩,?_,?_,?_,t3.ptr,?_,flow⟩
  · exact (t3.regs 7 (by decide)).trans (t2.val.trans ((t1.other 3 (by decide)).trans
      ((t0.other 3 (by decide)).trans a.slot)))
  · exact (t3.regs 6 (by decide)).trans ((t2.other 6 (by decide)).trans
      ((t1.other 6 (by decide)).trans t0.val))
  · exact (t3.regs 2 (by decide)).trans ((t2.other 2 (by decide)).trans
      (t1.val.trans (congrArg (fun x => x + (0xc0#8).signExtend 64) (t0.other 5 (by decide)))))
  · have same : currentWord (M r (k+4)) = currentWord (M r k) := by
      apply keepLoad flow _ _ (by decide)
      intro x hx
      change 0x20d1f0 ≤ x.toNat ∧ x.toNat < 0x20d1f0+4 at hx
      unfold StackPart
      omega
    rw [same,a.idle]
    exact (by decide +kernel : ∀ i, (0xffffffff : BitVec 32) ≠ slotWord i) s

theorem Call.root_eq (a : Call r k root s) : afterUnmap (M r (k+4)) root s = root := by
  have ne : memLoad (M r (k+4)) 0x20d1f0 32 ≠ BitVec.ofNat 32 s.val := by
    have eq : slotWord s = BitVec.ofNat 32 s.val := (by decide +kernel : ∀ i, slotWord i = BitVec.ofNat 32 i.val) s
    rw [←eq]; exact a.idle
  exact ite_eq_right ne

private theorem restore (o : Ordinary r) (h : Reached r k root 0x2016c0)
    (p : R r k 4 = sp) (a : Saved (M r k) sp s) :
    ∃ l, Still r k l ∧ R r l 0 = R r k 0 ∧
      ((R r k 0 = 0 ∧ Reached r l root (resume s)) ∨
       (R r k 0 ≠ 0 ∧ Reached r l root 0x2081e2)) := by
  obtain ⟨x,y,z,a,b,c,d,e,words⟩ := a
  have t0 : Changed r k root 0x2016c4 4 (R r k 4 + 48) :=
    Trap.add64Imm8Step o h 0x48 0xc4 0x30 (by decide) rfl rfl b2016c0
  have p0 : R r (k+1) 4 = sp+48 := t0.val.trans (congrArg (fun v => v+48) p)
  have w1 := words.above (.plain t0.below)
  have t1 := pop o t0.dest p0 w1.first 0x5b (by unfold PopOpcode; decide) (by decide) b2016c4
  have w2 := w1.shift t1.below
  have t2 := popHi o t1.dest t1.ptr w2.first 0x5e (by unfold PopOpcode; decide) (by decide) b2016c5
  have w3 := w2.shift t2.below
  have t3 := pop o t2.dest t2.ptr w3.first 0x5d (by unfold PopOpcode; decide) (by decide) b2016c7
  have w4 := w3.shift t3.below
  have t4 := leave o t3.dest t3.ptr w4.first (by decide) b2016c8
  have w5 := w4.shift t4.below
  have ax : R r (k+5) 0 = R r k 0 := by
    unfold Sched.R
    rw [t4.other 0 (by decide),t3.regs 0 (by decide) (by decide),
      t2.regs 0 (by decide) (by decide),t1.regs 0 (by decide) (by decide),t0.other 0 (by decide)]
  obtain ⟨t5,zf,_⟩ := Channel.test64SelfStep o t4.dest 0x48 0xc0 (by decide) rfl rfl b2081d4
  change cc (stage r (k+6)) 4 = decide (R r (k+5) 0 = 0) at zf
  have nz : cc (stage r (k+6)) 5 = !(decide (R r k 0 = 0)) := by
    rw [ax] at zf
    rw [←zf,cc,cc,condHolds_5,condHolds_4]
  have t6 := cond8 o t5.dest 5 9 _ nz b2081d7 (by decide)
  have st : Still r k (k+7) := ((t0.still.trans t1.still).trans (t2.still.trans t3.still)).trans
    ((t4.still.trans t5.still).trans t6.still)
  have val : R r (k+7) 0 = R r k 0 := (t6.regs 0).trans ((t5.regs 0).trans ax)
  have pc := t6.dest
  by_cases ok : R r k 0 = 0
  · rw [decide_eq_true ok] at pc
    have w7 := w5.above (.plain (t5.still.trans t6.still).frame)
    have pp := (t6.regs 4).trans ((t5.regs 4).trans t4.val)
    have t7 := pop o (show Reached r (k+7) root 0x2081d9 from pc) pp w7.first
      0x5b (by unfold PopOpcode; decide) (by decide) b2081d9
    have w8 := w7.shift t7.below
    have t8 := popHi o t7.dest t7.ptr w8.first 0x5c (by unfold PopOpcode; decide) (by decide) b2081da
    have w9 := w8.shift t8.below
    have t9 := popHi o t8.dest t8.ptr w9.first 0x5e (by unfold PopOpcode; decide) (by decide) b2081dc
    have w10 := w9.shift t9.below
    have t10 := popHi o t9.dest t9.ptr w10.first 0x5f (by unfold PopOpcode; decide) (by decide) b2081de
    have w11 := w10.shift t10.below
    have t11 := pop o t10.dest t10.ptr w11.first 0x5d (by unfold PopOpcode; decide) (by decide) b2081e0
    have w12 := w11.shift t11.below
    have low : (resume s).toNat < 2^32 := (by decide : ∀ i, (resume i).toNat < 2^32) s
    have t12 := leave o t11.dest t11.ptr w12.first low b2081e1
    refine ⟨k+13,st.trans (((t7.still.trans t8.still).trans (t9.still.trans t10.still)).trans
      (t11.still.trans t12.still)),?_,Or.inl ⟨ok,t12.dest⟩⟩
    unfold Sched.R at val ⊢
    rw [t12.other 0 (by decide),t11.regs 0 (by decide) (by decide),
      t10.regs 0 (by decide) (by decide),t9.regs 0 (by decide) (by decide),
      t8.regs 0 (by decide) (by decide),t7.regs 0 (by decide) (by decide),val]
  · rw [decide_eq_false ok] at pc
    exact ⟨k+7,st,val,Or.inr ⟨ok,pc⟩⟩

structure Result (r : KernelRun) (k l : Nat) (root : Word) (s : Fin 16) : Prop where
  call : Call r k root s
  tables : TablesPreserved r k l s
  idle : currentWord (M r l) = 0xffffffff
  outcome : (R r l 0 = 0 ∧ Reached r l root (resume s)) ∨
    (R r l 0 ≠ 0 ∧ Reached r l root 0x2081e2)
  trail : Sched.Trail r k l (commitChanges s (R r k 4))

theorem run {file : FileData} (o : Ordinary r) (a : Site r k root s)
    (unmap : UnmapAllCb r root) (read : RamfsReadCb r root depth file) (maps : UserMapPageCb r root)
    (frame : Frame r (k+4) root s) (g : ElfExec.CommitAccess (commitFrame r (k+4) root s) depth file) :
    ∃ l, Result r k l root s := by
  have front := enter o a
  have sel := front.root_eq
  obtain ⟨j,back⟩ := boot_image_commit o unmap (sel.symm ▸ read : RamfsReadCb r
    (afterUnmap (M r (k+4)) root s) depth file) (sel.symm ▸ maps) front.idle frame front.entry front.di g
  have tr : Sched.Trail r k j (commitChanges s (R r k 4)) := by
    have pre : Sched.Trail r k (k+4) (commitChanges s (R r k 4)) :=
      trailOfFlow front.flow (fun _ st => .inl (.inl st))
    have lo := a.room.fst.lo
    have hi := a.room.fst.hi
    have le : (R r (k+4) 4).toNat ≤ (R r k 4).toNat := by
      rw [front.ptr]
      rw [BitVec.toNat_sub,show (8 : Word).toNat = 8 from rfl] at lo hi ⊢
      omega
    exact pre.trans (back.returned.trail.widen (widenStack .commit s (R r k 2) le))
  have saved : Saved (M r j) (R r k 4) s := by
    obtain ⟨x,y,z,b,c,d,e,f,words⟩ := a.stack
    refine ⟨x,y,z,b,c,d,e,f,words.above ?_⟩
    intro w lo hi
    apply tr.frame _ (.inl hi)
    have := words.first.lo
    have top := a.room.fst.hi
    have bot := a.room.fst.lo
    have layout := layoutData s
    have sn := s.isLt
    rw [BitVec.toNat_sub,show (8 : Word).toNat = 8 from rfl] at top bot
    rw [BitVec.toNat_add,show (48 : Word).toNat = 48 from rfl] at lo
    unfold commitChanges loadChanges Sched.localStack pageChanges leaves userBytes procBytes
      resetChanges Sched.area
    unfold procBytes
    omega
  have dest := back.returned.dest
  rw [sel] at dest
  have p := back.returned.ptr
  rw [front.ptr,BitVec.sub_add_cancel] at p
  obtain ⟨l,st,ax,out⟩ := restore o dest p saved
  have all := tr.trans (trailStill st)
  have hi := a.room.fst.hi
  have lo := a.room.fst.lo
  rw [BitVec.toNat_sub,show (8 : Word).toNat = 8 from rfl] at hi lo
  exact ⟨l,front,commitTrail_preserves_tables all (by omega),(current all).trans a.idle,
    by rw [ax]; exact out,all⟩

end BootReset
end JobChannel.HTTPS.Agent.Release
