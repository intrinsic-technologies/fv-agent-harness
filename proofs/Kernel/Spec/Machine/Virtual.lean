import Kernel.Spec.Elf
import Kernel.Spec.Layout
import Kernel.Spec.Platform
import Kernel.Spec.Machine.Model

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Kernel.Spec.Machine

open X86 X86.Machine X86.Helpers Kernel.Spec.Platform

abbrev Address := BitVec 64

structure AddressSpace where
  cr3 : Address
  aligned : cr3.toNat % 4096 = 0
  rootBound : cr3.toNat < 2 ^ 48
  vaToPa : Address → Option Address
  tableFrame : Nat → Prop

structure View (a : AddressSpace) where
  ram : Ram

instance {a : AddressSpace} : PhysicalMemory (View a) where
  read m va := (a.vaToPa va).bind fun pa => m.ram[pa]?
  write m va b := match a.vaToPa va with
    | some pa => ⟨m.ram.insert pa b⟩
    | none => m

def hardware {a : AddressSpace} (t : X86.State (View a)) : RamState :=
  { t with external := t.external.ram }

def lifted (a : AddressSpace) (s : RamState) : X86.State (View a) :=
  { s with external := ⟨s.external⟩ }

end Kernel.Spec.Machine

namespace JobChannel.Startup

open Kernel.Spec.Elf

abbrev entry : BitVec 64 := 0x100000000
abbrev mainPc : BitVec 64 := entry + 32
abbrev returnPc : BitVec 64 := entry + 19
abbrev exitPc : BitVec 64 := entry + 27

def ph (img : ByteArray) := baU64LE img 32
def offset (img : ByteArray) := baU64LE img (ph img + 8)
def base (img : ByteArray) := baU64LE img (ph img + 16)
def fileSize (img : ByteArray) := baU64LE img (ph img + 32)

end JobChannel.Startup

namespace JobChannel.Startup.RingThree

open Kernel.Spec.Layout

def lowSlotFixture : LayoutConfig :=
  { c6iMetalLayout with
    pageTables := ⟨0x01A00000#64, 0x02000000⟩
    ramfsPool := ⟨0x03A00000#64, 0x08000000⟩
    slotBase := fun i =>
      if i.val == 0 then 0x0BA00000#64
      else if i.val == 1 then 0x13A00000#64
      else BitVec.ofNat 64 (0x1BA00000 + (i.val - 2) * 0x04000000)
    slotSize := fun i => if i.val < 2 then 0x08000000 else 0x04000000
    slotPml4 := fun i => BitVec.ofNat 64 (0x01E10000 + i.val * 0x40000)
    requiredPhysBits := 32 }

def word (frame flags : Nat) : BitVec 64 := BitVec.ofNat 64 (frame * 4096 + flags)
def rootFrame (l : LayoutConfig) (i : Fin 16) := (l.slotPml4 i).toNat / 4096
def firstFrame (l : LayoutConfig) (i : Fin 16) := (l.slotBase i).toNat / 4096

structure Placement where
  root : Nat
  data : Nat
  before : root + 4 ≤ data
  small : data + 512 ≤ 2 ^ 36

end JobChannel.Startup.RingThree

namespace JobChannel.Startup.Window

open X86 X86.Machine X86.Helpers Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Elf
open Kernel.Spec.Machine JobChannel.Startup.RingThree

abbrev extent : Nat := 2 ^ 26
abbrev pages : Nat := 16384
abbrev startVA : Nat := 2 ^ 32

structure Home where
  root : Nat
  data : Nat
  before : root + 35 ≤ data
  small : data + pages ≤ 2 ^ 36

def Fits (l : LayoutConfig) (i : Fin 16) :=
  rootFrame l i + 35 ≤ firstFrame l i ∧
  firstFrame l i + pages ≤ 2 ^ 36 ∧
  word (rootFrame l i) 0 = l.slotPml4 i ∧
  firstFrame l i * 4096 = (l.slotBase i).toNat ∧
  (firstFrame l i + pages) * 4096 ≤ 2 ^ l.requiredPhysBits ∧
  extent ≤ l.slotSize i ∧ l.activeSlotOfCR3 (l.slotPml4 i) = some i

instance (l : LayoutConfig) (i : Fin 16) : Decidable (Fits l i) := by
  unfold Fits
  infer_instance

def Apart (l : LayoutConfig) : Prop :=
  ∀ i j, (rootFrame l i + 35) * 4096 ≤ (l.slotBase j).toNat ∧
    (i ≠ j → (l.slotRange i).disjoint (l.slotRange j) ∧
      (rootFrame l i + 35 ≤ rootFrame l j ∨ rootFrame l j + 35 ≤ rootFrame l i))

instance (l : LayoutConfig) : Decidable (Apart l) := by
  unfold Apart PhysRange.disjoint
  infer_instance

def home {l : LayoutConfig} {i : Fin 16} (h : Fits l i) : Home :=
  ⟨rootFrame l i, firstFrame l i, h.1, h.2.1⟩

abbrev Present := Nat → Bool

def IsMapped (live : Present) (v : Nat) :=
  startVA ≤ v ∧ v < startVA + extent ∧ live ((v - startVA) / 4096) = true

instance (live : Present) (v : Nat) : Decidable (IsMapped live v) := by
  unfold IsMapped
  infer_instance

def view (a : Home) (live : Present) : AddressSpace where
  cr3 := word a.root 0
  aligned := by
    have := a.small
    have := a.before
    simp only [word, BitVec.toNat_ofNat]
    omega
  rootBound := by
    have := a.small
    have := a.before
    simp only [word, BitVec.toNat_ofNat]
    omega
  vaToPa v := if IsMapped live v.toNat then some (word a.data (v.toNat - startVA)) else none
  tableFrame n := a.root ≤ n ∧ n < a.root + 35

def Span (live : Present) (pos len : Nat) : Prop :=
  ∀ k < len, IsMapped live (pos + k)

def page (v : Nat) := (v - startVA) / 4096

def pagesTouched (v n : Nat) :=
  List.range' (page v) (page (v + n - 1) + 1 - page v)

def preflight (live : Present) (v n : Nat) : Bool :=
  if n = 0 then true
  else decide (startVA ≤ v ∧ v + n < 2 ^ 64 ∧ v + n ≤ startVA + extent) &&
    (pagesTouched v n).all live

structure Slice where
  start : Nat
  count : Nat
  deriving DecidableEq, Repr

def portions (pos len : Nat) : List Slice :=
  if len = 0 then []
  else
    let n := min len (4096 - pos % 4096)
    ⟨pos, n⟩ :: portions (pos + n) (len - n)
termination_by len

def stackTopVA : Nat := 0x103ff0000
def stackBaseVA : Nat := stackTopVA - 2 ^ 20

structure Block where
  start : Nat
  length : Nat
  deriving DecidableEq, Repr

def Block.overlaps (r : Block) (j : Nat) : Bool :=
  let a := startVA + j * 4096
  decide (r.start < a + 4096 ∧ a < r.start + r.length)

def Block.inside (r : Block) : Prop :=
  startVA ≤ r.start ∧ r.start + r.length ≤ startVA + extent

def loadBlock (img : ByteArray) (i : Nat) :=
  let n := JobChannel.Startup.ph img + i * 56
  if baU32LE img n = 1 then some (Block.mk (baU64LE img (n + 16)) (baU64LE img (n + 40))) else none

def stack : Block := ⟨stackBaseVA, 2 ^ 20⟩

def blocks (img : ByteArray) :=
  stack :: (List.range (baU16LE img 56)).filterMap (loadBlock img)

def initial (img : ByteArray) : Present :=
  let parts := blocks img
  fun j => parts.any (·.overlaps j)

def WriteBack [Bindings] (a : Home) (live : Present) (s : RamState) :=
  ∀ va pa, (view a live).vaToPa va = some pa →
    (Get_Memory_Type pa 0).run s = (.ok .Memory_Type_Write_Back, s)

def base (a : Home) (v : Nat) := word a.data (v - startVA)

abbrev virtual (a : Home) (live : Present) (ram : Ram) := View.mk (a := view a live) ram

def Within (a : Home) (pos len : Nat) (m m' : Ram) : Prop :=
  ∀ x : Address, (∀ k < len, base a pos + BitVec.ofNat 64 k ≠ x) → m'[x]? = m[x]?

end JobChannel.Startup.Window

namespace JobChannel.Startup.Virtual

open X86 X86.Machine X86.Helpers Kernel.Spec.Platform
open Kernel.Spec.Machine JobChannel.Startup.Window

abbrev Slot (a : Home) (live : Present) := View (view a live)
abbrev Cpu (a : Home) (live : Present) := X86.State (Slot a live)
abbrev ceiling := Window.startVA + Window.extent

def rebase (l ph : Address_Translation) : Address_Translation :=
  { ph with
    translation1 := { ph.translation1 with physical_address := l.linear_address }
    translation2 := { ph.translation2 with
      physical_address :=
        BitVec.add l.linear_address (BitVec.ofNat 64 ph.translation1.size_in_bytes.toNat) } }

/-- The page walk runs in physical RAM; byte access hooks use the slot view. -/
scoped instance walk {a : Home} {live : Present} [Bindings] :
    Translate_Linear_To_Physical.Semantics (Slot a live) where
  call l mode s :=
    let (r, t) := (Translate_Linear_To_Physical l mode).run (hardware s)
    (r.map (rebase l), lifted (view a live) t)

scoped instance delivery {a : Home} {live : Present} [Bindings] :
    Handle_Vectored_Event.Semantics (Slot a live) :=
  Handle_Vectored_Event.defaultSemantics

end JobChannel.Startup.Virtual
