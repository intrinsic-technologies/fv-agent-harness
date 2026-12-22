import Harness.Proofs.ProcessResultsOverflowFlag

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3200000

namespace JobChannel.HTTPS.Agent.ProcessResults.Overflow
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open Controller (word natWord)
variable {s a t u : CPU} {ys xs : Bytes} {off pc last n : Nat} {c : Region} {reg : Reg}

def AddLength (c : Region) (pc last : Nat) (reg : Reg) : Prop :=
  ∀ {s : CPU} {off n : Nat}, Binary.Site c s pc → Loaded s.external →
    gpr s 7 = 0x10000c000 → gpr s reg = word n →
    memLoad s.external 0x10000c008 64 = word off → off + n ≤ 16384 →
    ∃ t, ToolsTrace.LocalPath c s t ∧ Binary.Site c t last ∧
      gpr t = gpr s ∧ Changed s.external t.external (SpanAt 0x10000c008 8) ∧
      memLoad t.external 0x10000c008 64 = word (off + n) ∧
      Resident t.external 0x10000c008 (le32 (off + n))

theorem unchanged (add : AddLength c pc last reg) (p : Binary.Site c s pc) (h : Accum s xs)
    (sat : 16384 ≤ xs.length) (ptr : gpr s 7 = 0x10000c000) (empty : gpr s reg = 0) :
    ∃ t, Stored c last s t xs := by
  have len := count h
  rw [Nat.min_eq_right sat] at len
  obtain ⟨t,path,site,regs,delta,value,size⟩ :=
    add (n := 0) p h.descriptor.image ptr empty len (by decide)
  exact ⟨t,path,site,emptyAppend h sat delta value size,
    delta.widen (fun _ m => Or.inl (Or.inr (Or.inr m))),fun i _ => congrFun regs i⟩

structure Copied (c : Region) (pc : Nat) (reg : Reg) (s t : CPU) (off : Nat) : Prop where
  path : ToolsTrace.LocalPath c s t
  site : Binary.Site c t pc
  frame : Changed s.external t.external (writtenAt s (bump replyBufferAddr off) (16384-off))
  keep : Keep s t [0,1,2,8,9,10]
  length : gpr t reg = word (16384-off)

theorem Copied.prepend {j : Nat} (h : Copied c pc reg a t off)
    (path : ToolsTrace.Cursor c s a j) (kept : Keep s a [0,1,2,8,9,10]) :
    Copied c pc reg s t off := by
  have sp : stackPtr a = stackPtr s := kept 4 (by decide)
  have eq : pushAddr a = pushAddr s := by rw [pushAddr,sp]; rfl
  refine ⟨path.route.join h.path,h.site,?_,
    fun i ne => (h.keep i ne).trans (kept i ne),h.length⟩
  have frame := h.frame
  unfold writtenAt at frame ⊢
  rw [path.mem,eq] at frame
  exact frame

theorem Copied.finish (h : Copied c pc reg a t off) (add : AddLength c pc last reg)
    (marked : Flagged c s a off) (room : stack s) (ptr : gpr s 7 = 0x10000c000)
    (bound : off ≤ 16384) (long : 16384 < ys.length) :
    ∃ u, Stored c last s u ys := by
  have base : replyBufferAddr.toNat = 0x10002c200 := rfl
  have start := bump_nat replyBufferAddr off (by omega)
  have addr : (0x10000c008 : Word).toNat = 0x10000c008 := rfl
  have sp : stackPtr a = stackPtr s := congrFun marked.regs 4
  have eq : pushAddr a = pushAddr s := by rw [pushAddr,sp]; rfl
  have space : stack a := by unfold stack; rw [eq]; exact room
  have slot := space.1
  have len : memLoad t.external 0x10000c008 64 = word off := by
    rw [h.frame.load _ _ (by decide) (by unfold writtenAt SpanAt; intros; omega),marked.len]
  obtain ⟨u,path,site,regs,delta,n',_⟩ := add h.site (h.frame.live marked.desc.image)
    (by rw [h.keep 7 (by decide),marked.regs,ptr]) h.length len (by omega)
  rw [show off + (16384 - off) = 16384 by omega] at n'
  have frame : Changed a.external u.external (putChanges a) :=
    (h.frame.widen (Q := putChanges a) (by unfold writtenAt putChanges SpanAt; intros; omega)).trans
      (delta.widen (fun _ hit => Or.inr (Or.inr hit)))
  have out := capped marked.desc marked.flag long space frame n'
  unfold putChanges at frame
  rw [eq] at frame
  refine ⟨u,(marked.path.join h.path).join path,site,out,
    (marked.frame.widen (Q := changes s) (fun _ hit => Or.inr hit)).trans (frame.widen (fun _ hit => Or.inl hit)),?_⟩
  intro i ne
  rw [regs,h.keep i ne,marked.regs]

theorem input {src : Word} (live : Loaded s.external) (room : stack s)
    (bound : off < 16384)
    (area : 0x100003000 ≤ src.toNat ∧ src.toNat + n ≤ 0x100047000)
    (sep : 0x100030200 ≤ src.toNat ∨ src.toNat + n ≤ 0x10002c200)
    (enough : 16384 - off ≤ n) (read : gpr s 6 = src) (len : gpr s 2 = word (16384 - off)) :
    ∃ bs, AppendInput s src (bump replyBufferAddr off) bs ∧ bs.length = 16384 - off := by
  have base : replyBufferAddr.toNat = 0x10002c200 := rfl
  have start := bump_nat replyBufferAddr off (by omega)
  obtain ⟨bs,data,size⟩ := available (src := src) (n := 16384 - off) live (.inl (by omega))
  exact ⟨bs,⟨live,room,data,by omega,by omega,by omega,read,by rw [size,len]⟩,size⟩

end JobChannel.HTTPS.Agent.ProcessResults.Overflow
