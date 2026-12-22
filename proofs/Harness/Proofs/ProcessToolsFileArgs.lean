import Harness.Proofs.ProcessToolsRestore

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace JobChannel.HTTPS.Agent.ProcessTools.Installer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Controller (word shrink32 widen32)
open ToolsShared ToolsArgs ToolsEffects
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {s t a u b y : CPU} {m : Mem} {e : Entry} {i j k : Nat} {v : BitVec 32}

private theorem lowHalf (m : Mem) (addr : Word) :
    memLoad m addr 32 = (memLoad m addr 64).setWidth 32 := by
  have high (v : BitVec 32) (n : Nat) (big : 32 ≤ n) : v <<< n = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [show ¬ n ≤ i by omega]
  have le : 32 ≤ 64 := by decide
  unfold memLoad
  rw [show List.range (32 / 8) = [0,1,2,3] from rfl,
    show List.range (64 / 8) = [0,1,2,3,4,5,6,7] from rfl]
  simp only [List.foldl_cons,List.foldl_nil,BitVec.setWidth_or,BitVec.setWidth_shiftLeft_of_le le,
    BitVec.setWidth_ofNat_of_le le,high _ (8*4) (by decide),high _ (8*5) (by decide),
    high _ (8*6) (by decide),high _ (8*7) (by decide)]
  simp

theorem fileRange (h : e ∈ manifest) :
    e.mode < 2^32 ∧ e.size < 2^32 ∧ 0 < e.size ∧
      0x100003000 ≤ (pcAt e.data).toNat ∧ (pcAt e.data).toNat + e.size ≤ 0x1000af320 := by
  simp only [manifest,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> decide +kernel

private theorem RowFrame.cell (h : RowFrame s i e) (off : Nat) (bytes : Nat)
    (field : (off = 8 ∧ bytes = 4) ∨ (off = 16 ∧ bytes = 8) ∨ (off = 24 ∧ bytes = 8)) :
    gpr s 14 + (0x10000c020#64 <<< 0) + word off = pcAt (entryAddress i + off) ∧
      Area (pcAt (entryAddress i + off)) bytes := by
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp h.entry
  change i < 4 at lt
  rw [h.offset]
  rcases field with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl <;>
    unfold Area <;> decide +kernel

structure FileCall (t : CPU) (i : Nat) (e : Entry) (success : BitVec 32) : Prop
    extends RowFrame t i e where
  site : Binary.Site installer t 0x185c
  locals : Locals t.external e success
  pathArg : gpr t 7 = pcAt e.addr
  mode : gpr t 6 = word e.mode
  contents : gpr t 2 = pcAt e.data
  size : gpr t 1 = word e.size

theorem Scanning.fileCall (h : Scanning s i e 0x1842 k v) :
    ∃ t, ParserRoute s t ∧ t.external = s.external ∧ FileCall t i e v := by
  have row := entry_here h.mem h.words h.entry
  have small := (fileRange (List.mem_of_getElem? h.entry)).1
  obtain ⟨a,ma⟩ := h.toRowFrame.cell 8 4 (by decide)
  obtain ⟨b,mb⟩ := h.toRowFrame.cell 16 8 (by decide)
  obtain ⟨c,mc⟩ := h.toRowFrame.cell 24 8 (by decide)
  change gpr s 14 + (0x10000c020#64 <<< 0) + 8 = _ at a
  change gpr s 14 + (0x10000c020#64 <<< 0) + 16 = _ at b
  change gpr s 14 + (0x10000c020#64 <<< 0) + 24 = _ at c
  have d : gpr s 5 + (-56#64) = 0x103feff38 := by rw [h.bp]; rfl
  obtain ⟨t,p,name,mode,data,size,keep⟩ := installFileArgs_traced h.site
    (by rw [a]; exact h.mem.read ma) (by rw [b]; exact h.mem.read mb)
    (by rw [c]; exact h.mem.read mc) (by rw [d]; exact h.mem.read (by unfold Area; decide))
  rw [d,h.locals.ptr] at name
  rw [a,lowHalf,row.modeWord,shrink32 small,widen32 small] at mode
  rw [b,row.dataWord] at data
  rw [c,row.sizeWord] at size
  refine ⟨t,.ofLocal p.route,p.mem,⟨?_,?_,h.entry,(keep 4 (by decide)).trans h.sp,
      (keep 5 (by decide)).trans h.bp,(keep 3 (by decide)).trans h.index,
      (keep 14 (by decide)).trans h.offset⟩,p.toSite,?_,name,mode,data,size⟩
  · rw [p.mem]; exact h.mem
  · rw [p.mem]; exact h.words
  · rw [p.mem]; exact h.locals

end JobChannel.HTTPS.Agent.ProcessTools.Installer
