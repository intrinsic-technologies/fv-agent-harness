import Harness.Proofs.ProcessToolsData
import Harness.Proofs.ProcessToolsPrologue

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ProcessTools
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.CoreTransfer
open JobChannel.Controller (word)
open ToolsShared ToolsEffects
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
variable {m : Mem} {i a n : Nat} {e : Entry} {s : CPU}

def readOnly (a n : Nat) :=
  (List.range n).map fun i => ToolsElf.atOffset (0x1000+a+i)

theorem loaded_readOnly (h : Loaded m) (lo : 0x3000 ≤ a) (hi : a+n ≤ 0xb670) :
    Resident m (pcAt a) (readOnly a n) := by
  intro i lt
  have bound : i < n := by simpa only [readOnly,List.length_map,List.length_range] using lt
  have pos : pcAt a = bump 0x100003000 (a-0x3000) := by
    rw [show (0x100003000 : Word) = pcAt 0x3000 from rfl,bump,pcAt,pcAt,BitVec.add_assoc,
      ← BitVec.ofNat_add,Nat.add_sub_of_le lo]
  simp only [readOnly,List.getElem_map,List.getElem_range]
  rw [pos,← bump_add,h.ro _ (by omega),ToolsElf.byte,
    show 0x4000+(a-0x3000+i) = 0x1000+a+i by omega]

def entryAddress (i : Nat) := 0xc020 + 32*i

structure EntryHere (m : Mem) (i : Nat) (e : Entry) : Prop where
  index : manifest[i]? = some e
  pathWord : memLoad m (pcAt (entryAddress i)) 64 = pcAt e.addr
  modeWord : memLoad m (pcAt (entryAddress i + 8)) 64 = word e.mode
  dataWord : memLoad m (pcAt (entryAddress i + 16)) 64 = pcAt e.data
  sizeWord : memLoad m (pcAt (entryAddress i + 24)) 64 = word e.size
  path : Resident m (pcAt e.addr) (e.path.bytes ++ [0])
  contents : Resident m (pcAt e.data) e.file.data

private theorem manifestRange (mem : e ∈ manifest) :
    0x3000 ≤ e.addr ∧ e.addr+(e.path.bytes.length+1) ≤ 0xb670 ∧ 0x3000 ≤ e.data := by
  simp only [manifest,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl <;> decide +kernel

private theorem word_pc (a : Nat) : word (0x100000000+a) = pcAt a := by
  rw [word,BitVec.ofNat_add]
  rfl

private theorem tableAt (index : manifest[i]? = some e) : atTable e i = true := by
  have pos : (e,i) ∈ manifest.zipIdx := List.mem_zipIdx_iff_getElem?.mpr index
  exact List.all_eq_true.mp manifestPinned.2.2 (e,i) pos

private theorem rowInfo (ok : atTable e i = true) :
    fileWord (entryAddress i) = 0x100000000 + e.addr ∧
    fileWord (entryAddress i+8) = e.mode ∧
    fileWord (entryAddress i+16) = 0x100000000 + e.data ∧
    fileWord (entryAddress i+24) = e.size ∧
    readOnly e.addr (e.path.bytes.length+1) = e.path.bytes ++ [0] ∧
    (e.data+e.size ≤ 0xb670 ∨ (e.data = 0x47000 ∧ e.size ≤ 0x68320)) := by
  simp only [atTable,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨addr,mode⟩,data⟩,size⟩,name⟩,sz⟩ := ok
  exact ⟨addr,mode,data,size,name,sz⟩

private theorem loaded_contents (h : Loaded m) (lo : 0x3000 ≤ e.data)
    (hi : e.data+e.size ≤ 0xb670 ∨ (e.data = 0x47000 ∧ e.size ≤ 0x68320)) :
    Resident m (pcAt e.data) e.file.data := by
  rcases hi with hi | ⟨base, size⟩
  · have ne : e.data ≠ 0x47000 := by omega
    simp only [Entry.file, ite_eq_right ne]
    exact loaded_readOnly (a := e.data) (n := e.size) h lo hi
  · intro i lt
    simp only [Entry.file,List.length_map,List.length_range] at lt
    simp only [Entry.file,List.getElem_map,List.getElem_range,base]
    exact (h.compiler i (Nat.lt_of_lt_of_le lt size)).trans (congrArg some (ToolsElf.byte _))

theorem entry_here (h : Loaded m) (words : DataWords m) (index : manifest[i]? = some e) :
    EntryHere m i e := by
  obtain ⟨path,mode,data,size,location,limit⟩ := rowInfo (tableAt index)
  have lt : i < 4 := by
    obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp index
    exact hi
  have first : 0xc000 ≤ entryAddress i := by unfold entryAddress; omega
  have last : entryAddress i + 32 ≤ 0xc0b8 := by unfold entryAddress; omega
  obtain ⟨low,high,base⟩ := manifestRange (List.mem_of_getElem? index)
  have name := loaded_readOnly (a := e.addr) (n := e.path.bytes.length+1) h low high
  rw [location] at name
  refine ⟨index,?_,?_,?_,?_,name,loaded_contents h base limit⟩
  · exact (words _ first (by omega)).trans ((congrArg word path).trans (word_pc _))
  · exact (words (entryAddress i+8) (by omega) (by omega)).trans (congrArg word mode)
  · exact (words (entryAddress i+16) (by omega) (by omega)).trans
      ((congrArg word data).trans (word_pc _))
  · exact (words (entryAddress i+24) (by omega) (by omega)).trans (congrArg word size)

theorem EntryHere.file (h : EntryHere m i e) :
    Harness.Workspace.File.mk e.path e.mode e.file.data = e.file ∧
      e.file.data.length = e.size ∧ checkedPath e.path.bytes = true := by
  refine ⟨rfl,?_,(manifestSafe e (List.mem_of_getElem? h.index)).1⟩
  simp only [Entry.file,List.length_map,List.length_range]

end JobChannel.HTTPS.Agent.ProcessTools
