import Harness.Proofs.ProcessResultsOverflowSpec
import Harness.Proofs.ProcessResultsStringReturn

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2700000

namespace JobChannel.HTTPS.Agent.ProcessResults.Overflow
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open Controller (word natWord)
variable {s a t u : CPU} {xs bs : Bytes} {ret pc : Nat} {c : Region}

theorem move {P : Nat → Prop} (h : Accum s xs) (d : Changed s.external t.external P)
    (lo : ∀ j, P j → 0x100030200 ≤ j) : Accum t xs := by
  cases h with
  | fit buf => exact .fit (buf.move d lo)
  | full desc count flag over =>
    have n : (0x10000c008 : Word).toNat = 0x10000c008 := rfl
    have f : (0x10000c018 : Word).toNat = 0x10000c018 := rfl
    refine .full (desc.move d (by intro i hi; have := lo i hi; omega)) ?_ ?_ over
    · rw [d.load _ _ (by decide) (by intro j _ _ hit; have := lo j hit; omega),count]
    · rw [d.load _ _ (by decide) (by intro j _ _ hit; have := lo j hit; omega)]
      exact flag

theorem count (h : Accum s xs) :
    memLoad s.external 0x10000c008 64 = word (min xs.length 16384) := by
  cases h with
  | fit buf => rw [Nat.min_eq_left buf.bound,buf.count]
  | full _ n _ over =>
    change 16384 < xs.length at over
    rw [Nat.min_eq_right (by omega),n]
    rfl

def stack (s : CPU) : Prop :=
  0x103ef0000 ≤ (pushAddr s).toNat ∧ (pushAddr s).toNat + 8 ≤ 0x103ff0000

theorem pushed (room : ToolsShared.Room s) (call : ToolsTrace.Pushed s a pc (pcAt ret)) :
    stack a ∧ Changed s.external a.external (SpanAt (pushAddr s) 8) := by
  have sp := room.push
  unfold ToolsShared.Room at room
  constructor
  · unfold stack
    rw [pushAddr,call.sp,sub_nat (by change 8 ≤ _; omega)]
    change 0x103ef0000 ≤ (pushAddr s).toNat - 8 ∧ (pushAddr s).toNat - 8 + 8 ≤ 0x103ff0000
    omega
  · rw [call.mem]
    exact change _ _ _ (by omega)

def changes (s : CPU) (i : Nat) := putChanges s i ∨ SpanAt 0x10000c018 4 i

structure Stored (c : Region) (pc : Nat) (s t : CPU) (xs : Bytes) : Prop where
  route : ToolsTrace.LocalPath c s t
  site : Binary.Site c t pc
  buf : Accum t xs
  frame : Changed s.external t.external (changes s)
  keep : Keep s t [0,1,2,8,9,10]

theorem Stored.prepend {j : Nat} (h : Stored c pc a t xs)
    (path : ToolsTrace.Cursor c s a j) (kept : Keep s a [0,1,2,8,9,10]) :
    Stored c pc s t xs := by
  have sp : stackPtr a = stackPtr s := kept 4 (by decide)
  have eq : pushAddr a = pushAddr s := by rw [pushAddr,sp]; rfl
  refine ⟨path.route.join h.route,h.site,h.buf,?_,
    fun i ne => (h.keep i ne).trans (kept i ne)⟩
  have frame := h.frame
  unfold changes putChanges at frame ⊢
  rw [path.mem,eq] at frame
  exact frame

def ReturnAt (c : Region) (pc : Nat) : Prop :=
  ∀ {b : CPU}, Binary.Site c b pc → DataReadable b (stackPtr b) 8 →
    (stackTop b).toNat < memoryLimit Mem → Member c b ∧ ∃ t, ToolsTrace.Retired b t

theorem Stored.retire (h : Stored c pc s t xs) (retAt : ReturnAt c pc)
    (sp : 0x103ef0000 ≤ (stackPtr s).toNat ∧ (stackPtr s).toNat + 8 ≤ 0x103ff0000)
    (slot : stackTop s = pcAt ret) (resume : ToolsTrace.needed (pcAt ret) = 0)
    (low : (pcAt ret).toNat < memoryLimit Mem) :
    ∃ u, ToolsTrace.LocalPath c s u ∧ ReadyToStep u ∧ u.RIP = pcAt ret ∧ Accum u xs ∧
      Changed s.external u.external (changes s) ∧ stackPtr u = stackPtr s + 8 ∧
      Keep s u [0,1,2,4,6,7,8,9,10,11] := by
  have base : replyBufferAddr.toNat = 0x10002c200 := rfl
  have n : (0x10000c008 : Word).toNat = 0x10000c008 := rfl
  have f : (0x10000c018 : Word).toNat = 0x10000c018 := rfl
  have ptr : stackPtr t = stackPtr s := h.keep 4 (by decide)
  have off : (pushAddr s).toNat = (stackPtr s).toNat - 8 := by
    rw [pushAddr,sub_nat (by change 8 ≤ _; omega)]
    rfl
  have top : stackTop t = pcAt ret := by
    change memLoad t.external (stackPtr t) 64 = _
    rw [ptr,h.frame.load _ _ (by omega) (by unfold changes putChanges SpanAt; intros; omega)]
    exact slot
  obtain ⟨member,u,out⟩ := retAt h.site (h.buf.descriptor.image.read (.inr (by rw [ptr]; exact sp)))
    (by rw [top]; exact low)
  have site := out.rip.trans top
  refine ⟨u,h.route.join (.cons member (out.trace (by rw [site]; exact resume)) (.nil _)),out.ready,site,
    h.buf.same out.mem,by rw [out.mem]; exact h.frame,by rw [out.rsp,ptr],?_⟩
  intro i ne
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
  rw [out.keep i (by simp only [List.mem_singleton]; exact ne.2.2.2.1),
    h.keep i (by
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
      exact ⟨ne.1,ne.2.1,ne.2.2.1,ne.2.2.2.2.2.2.1,ne.2.2.2.2.2.2.2.1,ne.2.2.2.2.2.2.2.2.1⟩)]

theorem Stored.finish {entry : Nat} (h : Stored c pc a t xs) (retAt : ReturnAt c pc)
    (room : ToolsShared.Room s) (call : ToolsTrace.Pushed s a entry (pcAt ret))
    (low : (pcAt ret).toNat < memoryLimit Mem) :
    ∃ u, LibraryReturn s u ret xs ∧ ToolsTrace.LocalPath c a u := by
  obtain ⟨_,spill⟩ := pushed room call
  have sp := room.push
  unfold ToolsShared.Room at room
  have top : stackTop a = pcAt ret := by
    change memLoad a.external (stackPtr a) 64 = _
    rw [call.sp,call.slot]
  obtain ⟨u,path,ready,ip,buf,frame,rsp,keep⟩ :=
    h.retire retAt (by rw [call.sp]; omega) top call.resume low
  refine ⟨u,⟨.cons call.trace (.ofLocal path),ready,ip,buf,?_,?_⟩,path⟩
  · have off : (pushAddr a).toNat = (pushAddr s).toNat - 8 := by
      rw [pushAddr,call.sp,sub_nat (by change 8 ≤ _; omega)]
      rfl
    exact (spill.widen (Q := libraryWrites s) (by unfold libraryWrites Spills SpanAt; intros; omega)).trans
      (frame.widen (by unfold libraryWrites changes putChanges Spills SpanAt; intros; omega))
  · intro i ne
    by_cases eq : i = 4
    · subst i
      change stackPtr u = stackPtr s
      rw [rsp,call.sp,pushAddr,BitVec.sub_add_cancel]
    rw [keep i (by
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne ⊢
      exact ⟨ne.1,ne.2.1,ne.2.2.1,eq,ne.2.2.2⟩),
      call.keep i (by simp only [List.mem_singleton]; exact eq)]

end JobChannel.HTTPS.Agent.ProcessResults.Overflow
