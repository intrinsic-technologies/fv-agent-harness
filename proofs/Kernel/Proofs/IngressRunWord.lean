import Kernel.Proofs.IngressRunMacFields
import Kernel.Proofs.IngressRunSitesLength

namespace Kernel.Proofs.Direct.IngressFilter
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def octet (m : Ram) (p : Addr) (i : Nat) : Word :=
  low32 ((memLoad m (p + bump i) 8).setWidth 64)

def two (m : Ram) (p : Addr) (i : Nat) : Word :=
  (octet m p i <<< 8) ||| octet m p (i+1)

def four (m : Ram) (p : Addr) (i : Nat) : Word :=
  (((two m p i <<< 8) ||| octet m p (i+2)) <<< 8) ||| octet m p (i+3)

structure WordAt (x : View) (pc : Addr) (w : Word) (y : View) : Prop where
  ip : y.pc = pc
  value : low32 y.regs[0] = w
  keep : KeepsRegs [0,1] x.regs y.regs
  ram : y.ram = x.ram

variable {D : Addr → Prop} {x y z : View} {p pc next : Addr} {w bad : Word}
  {code : List UInt8} {d : Disp} {n : Nat}

theorem shl_value (old : StatusFlags) (of af : Bool) (c : Nat) (v : Word) :
    (shlSpec old of af c v).1 = v <<< c := rfl

theorem and_value (af : Bool) (v u : Word) : (andSpec af v u).1 = v &&& u := rfl

theorem Tests.header (h : Tests x pc bad y) (src : Header D p x) : Header D p y := by
  refine ⟨?_,?_,(h.keep 6 (by decide) (by decide)).trans src.data,
    (h.keep 7 (by decide) (by decide)).trans src.cfg⟩
  · rw [h.ram]; exact src.frame
  · rw [h.ram]; exact src.config

theorem Header.loadByte (src : Header D p x) (ip : x.pc = pc) (i : Nat) (next : Addr)
    (site : LoadAt pc code 4 8 0 (.base 6 d)) (disp : d.value = bump i)
    (fit : i + 1 ≤ 54) (advance : pc + 4 = next) :
    Leaf D [pc] x (WordAt x next (octet x.ram p i)) := by
  refine .read site ip (src.frame.sub i 1 fit) ?_ (.done ⟨advance,?_,?_,rfl⟩)
  · change x.regs[6] + d.value = _
    rw [src.data,disp]
  · direct_regs [octet]
  · intro j hj ne
    simp at ne
    direct_regs [Ne.symm ne.1]

theorem WordAt.more {pc₂ pc₃ : Addr} (h : WordAt x pc w y)
    (src : Header D p x) (i : Nat) (next : Addr)
    (shift : SlotModel.Site pc (PrepPci.shl32 0xe0 8))
    (site : LoadAt pc₂ code 4 8 1 (.base 6 d))
    (combine : SlotModel.Site pc₃ (PrepPci.or32 0xc8))
    (disp : d.value = bump i) (fit : i + 1 ≤ 54)
    (a : pc + 3 = pc₂) (b : pc₂ + 4 = pc₃) (c : pc₃ + 2 = next) :
    Leaf D [pc,pc₂,pc₃] y (WordAt x next ((w <<< 8) ||| octet x.ram p i)) := by
  have fr := src.frame.sub i 1 fit
  rw [← h.ram] at fr
  refine .issue shift h.ip trivial (fun _ => rfl) fun _ => .read site ?_ fr ?_
    (.issue combine b trivial (fun _ => rfl) fun _ => .done ⟨?_,?_,?_,h.ram⟩)
  · change y.pc + 3 = pc₂
    rw [h.ip,a]
  · have ea := (h.keep 6 (by decide) (by decide)).trans src.data
    change (y.put 0 _)[6] + d.value = _
    simp only [View.put,Vector.getElem_set]
    simp [ea,disp]
  · change pc₂ + 4 + 2 = next
    rw [b,c]
  · rw [← h.value,← h.ram]
    direct_regs [low32,octet,PrepPci.shl32,PrepPci.or32,shl_value,BitVec.setWidth_setWidth_of_le]
  · apply h.keep.trans
    intro j hj ne
    simp at ne
    direct_regs [PrepPci.shl32,PrepPci.or32,Ne.symm ne.1,Ne.symm ne.2]

theorem Header.loadTwo {pc₂ pc₃ pc₄ : Addr} {d' : Disp} {code' : List UInt8}
    (src : Header D p x) (ip : x.pc = pc) (i : Nat) (next : Addr)
    (site : LoadAt pc code 4 8 0 (.base 6 d))
    (shift : SlotModel.Site pc₂ (PrepPci.shl32 0xe0 8))
    (second : LoadAt pc₃ code' 4 8 1 (.base 6 d'))
    (combine : SlotModel.Site pc₄ (PrepPci.or32 0xc8))
    (disp : d.value = bump i) (disp' : d'.value = bump (i+1)) (fit : i + 2 ≤ 54)
    (a : pc + 4 = pc₂) (b : pc₂ + 3 = pc₃) (c : pc₃ + 4 = pc₄) (endPc : pc₄ + 2 = next) :
    Leaf D [pc,pc₂,pc₃,pc₄] x (WordAt x next (two x.ram p i)) :=
  (src.loadByte ip i pc₂ site disp (by omega) a).bind (qs := [pc₂,pc₃,pc₄]) fun _ h =>
    h.more src (i+1) next shift second combine disp' fit b c endPc

theorem Header.ipLength (src : Header D p x) (ip : x.pc = 0x207643) :
    Leaf D [0x207643,0x207647,0x20764a,0x20764e] x (WordAt x 0x207650 (two x.ram p 16)) :=
  src.loadTwo ip 16 0x207650 ip207643 ip207647 ip20764a ip20764e
    rfl rfl (by decide) rfl rfl rfl rfl

end Kernel.Proofs.Direct.IngressFilter
