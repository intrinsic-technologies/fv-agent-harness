import Harness.Proofs.ToolsSharedPair
import Harness.Proofs.ToolsSharedPathLayout

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace JobChannel.HTTPS.Agent.ToolsShared
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open _root_.JobChannel.Harness _root_.JobChannel.Harness.Tools ToolsArgs

variable {m m' m'' : Mem} {s t a u : CPU} {x y : Word} {P Q : Nat → Prop}
  {n i j k : Nat} {b : UInt8} {xs ys raw out buf : Bytes} {c : Region}
variable {tool : Tool} {d : ObjData} {st pc : Nat} {v second value : Bool}

structure ParserSite (s : CPU) (tool : Tool) : Prop where
  mem : Loaded s.external
  low : 0x103ef0400 ≤ (stackPtr s).toNat
  high : (stackPtr s).toNat + 8 ≤ 0x103ff0000
  target : (stackTop s).toNat < memoryLimit Mem
  tag : dword s 7 = tagWidth tool
  size : (dword s 2).toNat ≤ 65536
  input : gpr s 6 = 0x10001c0d0
  first : gpr s 1 = 0x10002c0d0
  second : gpr s 8 = 0x100040220
  val : gpr s 9 = 0x100030210

theorem ParserSite.room (p : ParserSite s tool) : Room s :=
  ⟨Nat.le_trans (by decide) p.low,p.high⟩

theorem ParserSite.endPos (p : ParserSite s tool) :
    (objEnd s).toNat = 0x10001c0d0 + (dword s 2).toNat := by
  have := p.size
  rw [objEnd,p.input,BitVec.toNat_add,BitVec.toNat_setWidth]
  change (0x10001c0d0 + _ % _) % _ = _
  omega

theorem ParserSite.pos (p : ParserSite s tool) (len : xs.length ≤ (dword s 2).toNat) :
    (objCur s xs).toNat = (objEnd s).toNat - xs.length := by
  have := p.endPos
  have := p.size
  rw [objCur,sub_nat (by rw [BitVec.toNat_ofNat]; omega),BitVec.toNat_ofNat]
  omega

theorem ParserSite.sp (p : ParserSite s tool) : (objSP s).toNat = (stackPtr s).toNat - 392 := by
  have := p.low
  have pos := p.room.sp 6 (by decide)
  have n : (0x158 : Word).toNat = 344 := rfl
  rw [objSP,sub_nat (by omega),pos,n]; omega

theorem ParserSite.call (p : ParserSite s tool) :
    (objSP s - 8).toNat = (stackPtr s).toNat - 400 := by
  have := p.low
  have := p.sp
  have n : (8 : Word).toNat = 8 := rfl
  rw [sub_nat (by omega),n]; omega

def ObjectArea (s : CPU) (j : Nat) :=
  (0x10000c0c0 ≤ j ∧ j < 0x10001c0d0) ∨
  (0x10002c0d0 ≤ j ∧ j < 0x100041000) ∨
  (0x103ef0000 ≤ j ∧ j+48 < (stackPtr s).toNat)

structure Chunk (m : Mem) (x : Word) (n : Nat) (xs : Bytes) : Prop where
  data : Resident m x xs
  bound : xs.length ≤ n

theorem Chunk.keep (h : Chunk m x n xs) (c : Changed m m' P)
    (small : x.toNat+n ≤ 2^64)
    (off : ∀ j, x.toNat ≤ j → j < x.toNat+n → ¬ P j) : Chunk m' x n xs := by
  have := h.bound
  exact ⟨c.bytes h.data (by omega) (fun j lo hi => off j lo (by omega)),this⟩

theorem Chunk.source (l : Loaded t.external) (h : Chunk t.external x n xs)
    (ok : Area x n) : ByteSource t x xs := by
  have := h.bound
  exact l.bytes h.data (by unfold Area at *; omega)

structure Ledger (s : CPU) (tool : Tool) (st : Nat) (d : ObjData) (m : Mem) : Prop where
  writes : Changed (savedMemory s 6) m (ObjectArea s)
  input : Resident m (objCur s d.rest) d.rest
  size : d.rest.length ≤ (dword s 2).toNat
  tag : memLoad m (slot s 60) 32 = tagWidth tool
  cur : 1 ≤ st → memLoad m (slot s 56) 64 = objCur s d.rest
  last : 2 ≤ st → memLoad m (slot s 48) 64 = objEnd s
  first : 5 ≤ st → Chunk m 0x10002c0d0 256 d.out.first
  second : 4 ≤ st → Chunk m 0x100040220 256 d.out.second
  val : 3 ≤ st → Chunk m 0x100030210 65537 d.out.value
  temp : Chunk m tempPtr 65537 d.temp
  saveS : 6 ≤ st → memLoad m (slot s 104) 64 = gpr s 8
  saveV : 7 ≤ st → memLoad m (slot s 112) 64 = gpr s 9
  saveK : 8 ≤ st → memLoad m (slot s 120) 64 = primaryAddr tool
  saveF : 9 ≤ st → memLoad m (slot s 96) 64 = gpr s 1
  saveW : 10 ≤ st → memLoad m (slot s 64) 32 = wanted tool
  blank : st ≤ 4 → d.out = ToolsArgs.blank

theorem Ledger.mem (h : Ledger s tool st d m) (p : ParserSite s tool) : Loaded m :=
  h.writes.live ((changeSaved p.room 6 (by decide)).live p.mem)

theorem Ledger.keepInput (h : Ledger s tool st d m) (p : ParserSite s tool)
    (c : Changed m m' (ObjectArea s)) : Resident m' (objCur s d.rest) d.rest := by
  have := p.size
  have := p.endPos
  have := p.pos h.size
  have := h.size
  exact c.bytes h.input (by omega) (by unfold ObjectArea; intros; omega)

theorem curSuffix (s : CPU) (xs ys : Bytes) :
    bump (objCur s (xs ++ ys)) xs.length = objCur s ys := by
  rw [bump,objCur,objCur,List.length_append,BitVec.ofNat_add,BitVec.add_comm
    (BitVec.ofNat 64 xs.length),← BitVec.sub_sub,BitVec.sub_add_cancel]

theorem residentAt (s : CPU) (m : Mem) (h : ∀ t : CPU, t.external = m → ByteSource t x raw) :
    Resident m x raw := (h {s with external := m} rfl).2

theorem Ledger.start (p : ParserSite s tool) (size : raw.length = (dword s 2).toNat)
    (input : ByteSourceAtTag s raw) : Ledger s tool 0 (initialData raw) (tagMemory s) := by
  have sp := p.room.slot 60 (by decide)
  have := p.low
  have c := changeTag p.room
  have src := residentAt s (tagMemory s) input
  have pos : objCur s raw = gpr s 6 := by
    have eq : BitVec.ofNat 64 raw.length = (dword s 2).setWidth 64 := by
      rw [size]; exact BitVec.eq_of_toNat_eq (by simp)
    rw [objCur,objEnd,eq,BitVec.add_sub_cancel]
  refine ⟨c.widen (by unfold SpanAt ObjectArea; intros; omega),
    by change Resident _ (objCur s raw) raw; rw [pos]; exact src,
    Nat.le_of_eq size,(tagStored p.room p.mem).trans p.tag,?_,?_,?_,?_,?_,⟨Resident.nil,by change 0 ≤ 65537; decide⟩,
    ?_,?_,?_,?_,?_,fun _ => rfl⟩ <;> intro h <;> omega

theorem Ledger.suffix (h : Ledger s tool st d m) (p : ParserSite s tool)
    (c : Changed m m' (ObjectArea s)) (eq : d.rest = xs ++ ys) :
    Resident m' (objCur s ys) ys := by
  have old := h.keepInput p c
  rw [eq] at old
  rw [← curSuffix s xs ys]
  exact old.tail

theorem ParserSite.slot (p : ParserSite s tool) {i : Nat} (hi : i ≤ 120) :
    (ToolsArgs.slot s i).toNat = (stackPtr s).toNat - 8 - i :=
  p.room.slot i hi

end JobChannel.HTTPS.Agent.ToolsShared
