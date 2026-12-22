import Harness.Proofs.ProcessResultsListPaths

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

namespace JobChannel.HTTPS.Agent.ProcessResults.ListDir
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open Harness.Spec.Headline

def rowAddr (off : Nat) : Word := bump 0x100040350 off

structure Row (m : Mem) (off : Nat) (e : ResultIO.Entry) : Prop where
  short : e.name.length ≤ 60
  clean : 0 ∉ e.name
  name : Resident m (rowAddr off + 11) (e.name ++ [0])
  size : memLoad m (rowAddr off + 8) 16 = 72
  kind : memLoad m (rowAddr off + 10) 8 = if e.directory then 4 else 8

variable {m : Mem} {off : Nat} {e : ResultIO.Entry} {s t : CPU}
  {ino name rest : Bytes} {dir : Bool}

private theorem readSize {x : Word} {ty : UInt8} (data : Resident m x [72,0,ty]) :
    memLoad m x 16 = 72 := by
  have lo := data 0 (show 0 < 3 by decide)
  have hi := data 1 (show 1 < 3 by decide)
  change PhysicalMemory.read m (x+0) = some 72 at lo
  change PhysicalMemory.read m (x+1) = some 0 at hi
  change ((0#16 ||| BitVec.ofNat 16 (memByte m (x+0)).toNat <<< (0:Nat)) |||
    BitVec.ofNat 16 (memByte m (x+1)).toNat <<< (8:Nat)) = _
  unfold memByte
  rw [lo,hi]
  rfl

theorem readRow (len : ino.length = 8) (small : name.length ≤ 60) (clean : 0 ∉ name)
    (data : Resident m (rowAddr off) (ino ++ [72,0,if dir then 4 else 8] ++ name ++
      List.replicate (61-name.length) 0 ++ rest)) :
    Row m off ⟨name,dir⟩ ∧ Resident m (rowAddr (off+72)) rest := by
  have hdr := data.head.head.head.tail
  rw [len] at hdr
  have contents := data.head
  rw [show 61-name.length = (60-name.length)+1 by omega,List.replicate_succ,
    List.append_assoc] at contents
  have body := contents.tail
  rw [List.length_append,len,show ([72,0,if dir then 4 else 8] : Bytes).length = 3 by rfl] at body
  have withZero : Resident m (rowAddr off + 11) ((name ++ [0]) ++ List.replicate (60-name.length) 0) := by
    rw [List.append_assoc]
    exact body
  have kind := resident8 hdr 2 (show 2 < 3 by decide)
  have addr : bump (bump (rowAddr off) 8) 2 = rowAddr off + 10 := by
    rw [← bump_add]
    rfl
  rw [addr] at kind
  refine ⟨⟨small,clean,withZero.head,readSize hdr,?_⟩,?_⟩
  · cases dir <;> exact kind
  · have endRow := data.tail
    have size : (ino ++ [72,0,if dir then 4 else 8] ++ name ++
        List.replicate (61-name.length) (0 : UInt8)).length = 72 := by
      simp only [List.length_append,List.length_cons,List.length_nil,List.length_replicate]
      omega
    rw [size] at endRow
    rw [rowAddr,bump_add]
    exact endRow

theorem rowNat (small : off ≤ 4096) : (rowAddr off).toNat = 0x100040350 + off := by
  have base : (0x100040350 : Word).toNat = 0x100040350 := rfl
  rw [rowAddr,bump_nat _ _ (by omega),base]

theorem libraryOutside (room : ToolsShared.Room s) {j : Nat}
    (lo : 0x100040350 ≤ j) (hi : j < 0x100047000) : ¬ libraryWrites s j := by
  have base : replyBufferAddr.toNat = 0x10002c200 := rfl
  have count : (0x10000c008 : Word).toNat = 0x10000c008 := rfl
  have err : (0x10000c018 : Word).toNat = 0x10000c018 := rfl
  unfold ToolsShared.Room at room
  unfold libraryWrites Spills SpanAt
  omega

theorem Row.move (row : Row s.external off e) (bound : off+72 ≤ 4096)
    (room : ToolsShared.Room s) (frame : Changed s.external t.external (libraryWrites s)) :
    Row t.external off e := by
  have addr := rowNat (off := off) (by omega)
  have field : ∀ i : Nat, i ≤ 11 →
      (rowAddr off + BitVec.ofNat 64 i).toNat = 0x100040350 + off + i := by
    intro i le
    rw [BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega
  have size : (rowAddr off + 8).toNat = 0x100040350 + off + 8 := field 8 (by decide)
  have kind : (rowAddr off + 10).toNat = 0x100040350 + off + 10 := field 10 (by decide)
  have name : (rowAddr off + 11).toNat = 0x100040350 + off + 11 := field 11 (by decide)
  have limit := row.short
  have len : (e.name ++ [0]).length ≤ 61 := by rw [List.length_append,List.length_singleton]; omega
  refine ⟨row.short,row.clean,frame.bytes row.name (by omega) ?_,?_,?_⟩
  · exact fun _ _ _ => libraryOutside room (by omega) (by omega)
  · rw [frame.load _ _ (by omega) (fun _ _ _ => libraryOutside room (by omega) (by omega)),row.size]
  · rw [frame.load _ _ (by omega) (fun _ _ _ => libraryOutside room (by omega) (by omega)),row.kind]

end JobChannel.HTTPS.Agent.ProcessResults.ListDir
