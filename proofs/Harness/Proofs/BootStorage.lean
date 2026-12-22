import Harness.Proofs.BootJournal

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Release

open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.KernelRamModel Harness.Spec.Runtime
open Device Low Low.Channel
open Low.Sched (M R)
open Low.Direct (StackPart)
open Low.RamfsMut (arena noneMask lengthOf)
open Low.RamfsMut.BootFS (Cold Literals Initialized)

variable {r : KernelRun} {k l start : Nat} {root ret sp : Word} {m : Ram}

structure Publications (xs : Stores) : Prop where
  obj : ∀ idx, Publication xs (ofileAddr idx + 8) 256
  block : ∀ i, ∀ j < 2048, Publication xs (inoBlock i j) (2^24+1)

def BootSuffix (r : KernelRun) (l start : Nat) : Prop :=
  l ≤ start ∧ ∀ j, l ≤ j → j < start → ∃ xs, Recorded r j xs ∧
    (∀ x, Ramfs.AllocationByte x → Avoids xs x) ∧
    ∀ idx, Publication xs (ofileAddr idx + 8) 256

def StorageBootCall (r : KernelRun) (start : Nat) : Prop :=
  ∃ k root sp ret, RamfsMut.Room (M r k) sp ∧ RamfsMut.Entry r k root 0x2037f0 sp ret ∧
    Direct.Mapped r k root ∧ Cold (M r k) ∧ Literals (M r k) ∧
    (∀ i : Fin 256, 4 ≤ i.val → lengthOf (M r k) i = 0) ∧
    (∀ idx, ofileIdx (M r k) idx = 0) ∧
    8388608 ≤ (memLoad (M r k) 0x20d008 64).toNat ∧
    ∀ l, SyscallResult r k l root ret sp (R r l 0) (arena sp noneMask) → BootSuffix r l start

def ObjectNumbers (m : Ram) := ∀ idx, (ofileIdx m idx).toNat < 256

theorem objAdvance (o : Ordinary r) {xs : Stores} (st : Recorded r k xs)
    (pub : ∀ idx, Publication xs (ofileAddr idx + 8) 256)
    (old : ObjectNumbers (M r k)) : ObjectNumbers (M r (k+1)) := by
  intro idx
  have := ofileAddr_bounds idx; have := ofile8_toNat idx
  exact st.publish o (by omega) (pub idx) (old idx)

theorem residentAdvance (o : Ordinary r) {xs : Stores} (st : Recorded r k xs)
    (res : Ramfs.Resident (M r k)) : Ramfs.Resident (M r (k+1)) := by
  intro x lo hi
  rw [st.replay o x (by omega)]
  exact replay_live _ _ _ (res _ lo hi)

theorem BootSuffix.advance (s : BootSuffix r l start) (o : Ordinary r)
    (res : Ramfs.Resident (M r l)) (nums : ObjectNumbers (M r l)) :
    Ramfs.AllocFrame (M r l) (M r start) ∧ Ramfs.Resident (M r start) ∧
    ObjectNumbers (M r start) := by
  obtain ⟨ord,st⟩ := s
  induction ord with
  | refl => exact ⟨fun _ _ => rfl,res,nums⟩
  | @step j hj ih =>
    obtain ⟨same,rj,oj⟩ := ih (fun i a b => st _ a (by omega))
    obtain ⟨xs,e,off,pub⟩ := st j hj (by omega)
    refine ⟨?_,residentAdvance o e rj,objAdvance o e pub oj⟩
    intro x hx
    rw [e.replay o x hx.low,(off x hx).frame]
    exact same x hx

theorem StorageBootCall.atEntry (call : StorageBootCall r start) (o : Ordinary r) :
    BootLayout r start ∧ Ramfs.Resident (M r start) ∧ Ramfs.RamfsInvariants (M r start) ∧
    ObjectNumbers (M r start) := by
  obtain ⟨k,root,sp,ret,room,entry,map,cold,lit,bss,clear,cap,afterCall⟩ := call
  obtain ⟨l,z,init,sizes⟩ := RamfsMut.BootFS.ramfs_init_full o room entry map cold lit
  have suffix := afterCall l z
  have res : Ramfs.Resident (M r l) := by
    intro x lo hi
    exact z.flow.live _ (.inl (by omega)) (room.tables _ (by omega) (by omega))
  have keep (a : Word) (n : Nat) (bd : a.toNat + n/8 ≤ 0x222ae0) :
      memLoad (M r l) a n = memLoad (M r k) a n := by
    apply flowMemLoadEq z.flow _ _ (by omega)
    intro j hj bad
    have := Pipes.small_add (a := a) (i := j) (by omega)
    rcases bad with ⟨lo,_⟩ | ⟨lo,_⟩ | bad
    · omega
    · omega
    · exact bad
  have nums : ObjectNumbers (M r l) := by
    intro idx
    have := ofileAddr_bounds idx; have := ofile8_toNat idx
    have eq : ofileIdx (M r l) idx = 0 := (keep _ _ (by omega)).trans (clear idx)
    rw [eq]; decide
  have inv : Ramfs.RamfsInvariants (M r l) := by
    apply init.invariants
    · intro i ne
      rw [sizes i ne]
      split
      · decide
      · rw [bss i (by omega)]; decide
    · rw [keep _ _ (by decide)]
      exact cap
  obtain ⟨frame,r0,o0⟩ := suffix.advance o res nums
  exact ⟨⟨k,l,root,sp,ret,z.flow.order,suffix.1,entry,z,init,init.keyPrivate⟩,
    r0,frame.inv inv,o0⟩

theorem StorageBootCall.bootStorage (call : StorageBootCall r start) (o : Ordinary r) :
    BootLayout r start ∧ Ramfs.Resident (M r start) ∧ Ramfs.RamfsInvariants (M r start) ∧
    ∀ i, Channel.BlockBounds (M r start) i := by
  obtain ⟨layout,live,inv,_⟩ := call.atEntry o
  exact ⟨layout,live,inv,inv.blockBounds⟩

structure LinkTables (m : Ram) : Prop where
  resident : Ramfs.Resident m
  objects : ObjectNumbers m
  blocks : ∀ i, Channel.BlockBounds m i

theorem LinkTables.advance (o : Ordinary r) {xs : Stores} (st : Recorded r k xs)
    (pub : Publications xs) (old : LinkTables (M r k)) : LinkTables (M r (k+1)) := by
  refine ⟨residentAdvance o st old.resident,objAdvance o st pub.obj old.objects,?_⟩
  intro i j hj
  have loc : (inoBlock i j).toNat = 0x222ae0 + 8296*i.val + (104+4*j) := inoNat _ (by omega)
  have := i.isLt
  have le := old.blocks i j hj
  exact Nat.le_of_lt_succ (st.publish o (by omega) (pub.block i j hj) (by omega))

theorem LinkTables.link (h : LinkTables m) (idx : Fin 128) : FileLink m idx := by
  let i : Fin 256 := ⟨(ofileIdx m idx).toNat,h.objects idx⟩
  exact ⟨h.resident,i,by simp [i],h.blocks i⟩

def LinkHistory (r : KernelRun) (start : Nat) (root : Word) :=
  ∀ k, Reached r k root 0x2021e0 → start ≤ k ∧
    ∀ j, start ≤ j → j < k → ∃ xs, Recorded r j xs ∧ Publications xs

theorem StorageBootCall.links (call : StorageBootCall r start) (o : Ordinary r)
    (hist : LinkHistory r start root) : ValidRamfsLinks r root := by
  obtain ⟨_,live,inv,obj⟩ := call.atEntry o
  intro k idx e arg refs kind
  obtain ⟨ord,all⟩ := hist k e
  suffices LinkTables (M r k) from this.link idx
  clear e arg refs kind
  induction ord with
  | refl => exact ⟨live,obj,inv.blockBounds⟩
  | @step j hj ih =>
    obtain ⟨_,st,pub⟩ := all j hj (by omega)
    exact LinkTables.advance o st pub (ih fun i lo hi => all i lo (by omega))

end JobChannel.HTTPS.Agent.Release
