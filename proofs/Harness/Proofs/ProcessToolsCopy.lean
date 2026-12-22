import Harness.Proofs.ProcessToolsLength

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace JobChannel.HTTPS.Agent.ProcessTools.Installer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Controller (word)
open ToolsShared ToolsArgs ToolsEffects
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {s t a u : CPU} {i : Nat} {e : Entry} {m m' : Mem}

def CopyArea (j : Nat) : Prop := Below j ∨ 0x10002c0d0 ≤ j ∧ j < 0x10002c1d0

theorem pathLength (h : e ∈ manifest) : 7 ≤ e.path.bytes.length ∧ e.path.bytes.length < 256 := by
  simp only [manifest,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> decide +kernel

private theorem destination (row : e ∈ manifest) (rdi : gpr a 7 = 0x10002c0d0)
    (sp : stackPtr a = 0x103feff28) : Dest a (e.path.bytes ++ [0]).length := by
  have len := (pathLength row).2
  constructor
  · rw [rdi,List.length_append,List.length_singleton]
    left
    change 0x100003000 ≤ 0x10002c0d0 ∧ 0x10002c0d0 + _ ≤ 0x100047000
    omega
  · rw [rdi]; decide
  · rw [rdi,sp,List.length_append,List.length_singleton]
    left
    change 0x10002c0d0 + _ + 8 ≤ 0x103feff28
    omega

theorem copyCall (site : Binary.Site installer s 0x17e8)
    (mem : Loaded s.external) (row : EntryHere s.external i e)
    (sp : stackPtr s = 0x103feff30) (arg : gpr s 7 = 0x10002c0d0)
    (ptr : gpr s 6 = pcAt e.addr) (len : gpr s 2 = word e.path.bytes.length + 1) :
    ∃ u, Binary.Site installer u 0x17ed ∧ ParserRoute s u ∧ stackPtr u = stackPtr s ∧
      (∀ r ∈ preserved, gpr u r = gpr s r) ∧ Changed s.external u.external CopyArea ∧
        Resident u.external 0x10002c0d0 (e.path.bytes ++ [0]) := by
  have room : DataWritable s (pushAddr s) 8 :=
    mem.write (by rw [pushAddr,sp]; unfold Area; decide)
  obtain ⟨a,push⟩ := call17e8_traced site room
  obtain ⟨frame,top,diff⟩ := callee push sp
  have loaded : Loaded a.external := by
    rw [push.mem]
    exact (change _ _ _ (by rw [pushAddr,sp]; decide)).live mem
  have rdi := (push.keep 7 (by decide)).trans arg
  have rsi := (push.keep 6 (by decide)).trans ptr
  have pinned := List.mem_of_getElem? row.index
  have size := (pathLength pinned).2
  have dest := destination pinned rdi (by rw [push.sp,pushAddr,sp]; rfl)
  have layout := writeLayout frame loaded (by rw [top]; decide) memcpyFound dest
  have start : Binary.Site memcpyCode a 0xef0 :=
    ⟨push.ready,push.rip,site.wide,loaded.code memcpyFound⟩
  obtain ⟨area,_,limit⟩ := nameRange pinned
  have input := copyInput frame loaded dest
    (by rw [rsi]; exact diff.bytes row.path (by omega) (by unfold Below StackBelow; intros; omega))
    (by rw [rsi]; exact area)
    (by rw [rsi,rdi]; exact .inl (Nat.le_trans limit (by decide)))
  have cnt : gpr a 2 = BitVec.ofNat 64 (e.path.bytes ++ [0]).length := by
    rw [push.keep 2 (by decide),len,List.length_append,List.length_singleton,BitVec.ofNat_add]
    rfl
  obtain ⟨u,res⟩ := memcpy_ret_traced start layout input cnt
    (by rw [List.length_append,List.length_singleton]; omega)
  have modif := prefixChange dest _ (Nat.le_refl _)
  have live := modif.live (diff.live mem)
  obtain ⟨site',path,same,keep⟩ := afterCall site push res live
  refine ⟨u,site',path,same,keep,?_,?_⟩
  · rw [res.mem]
    refine (diff.widen (fun _ h => Or.inl h)).trans (modif.widen ?_)
    intro j h
    right
    rw [SpanAt,rdi,List.length_append,List.length_singleton] at h
    change 0x10002c0d0 ≤ j ∧ j < 0x10002c0d0 + _ at h
    omega
  · rw [res.mem,← rdi]
    exact fullBytes frame loaded dest

structure Locals (m : Mem) (e : Entry) (success : BitVec 32) : Prop where
  flag : memLoad m 0x103feff44 32 = success
  ptr : memLoad m 0x103feff38 64 = pcAt e.addr

theorem Locals.kept {success : BitVec 32} (h : Locals m e success)
    (diff : Changed m m' CopyArea) : Locals m' e success := by
  have v : (0x103feff44 : Word).toNat = 0x103feff44 := rfl
  have w : (0x103feff38 : Word).toNat = 0x103feff38 := rfl
  constructor
  · rw [diff.load _ _ (by decide) (by unfold CopyArea Below StackBelow; intros; omega),h.flag]
  · rw [diff.load _ _ (by decide) (by unfold CopyArea Below StackBelow; intros; omega),h.ptr]

end JobChannel.HTTPS.Agent.ProcessTools.Installer
