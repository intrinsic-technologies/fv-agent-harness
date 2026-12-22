import Kernel.Proofs.IngressRunOffset

namespace Kernel.Proofs.Direct.IngressFilter
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {D : Addr → Prop} {x y z : View} {p pc : Addr} {bad count : Word}

theorem Count.header (h : Count x pc bad count y) (src : Header D p x) : Header D p y := by
  refine ⟨?_,?_,(h.keep 6 (by decide) (by decide)).trans src.data,
    (h.keep 7 (by decide) (by decide)).trans src.cfg⟩
  · rw [h.ram]; exact src.frame
  · rw [h.ram]; exact src.config

def lengthMask (bad total len : Word) : Word :=
  bad ||| ((total - 40) >>> 31) ||| ((len - (total + 14)) >>> 31)

def lengthPCs : List Addr :=
  [0x207643,0x207647,0x20764a,0x20764e,0x207650,0x207653,0x207657,0x20765a,0x20765d,
   0x207661,0x207663,0x207665,0x207668,0x20766b,0x20766f,0x207672,0x207675,0x207678]

theorem Header.countLength (src : Header D p x) (ip : x.pc = 0x207643) :
    Leaf D lengthPCs x (Count x 0x20767b
      (lengthMask (low32 x.regs[8]) (two x.ram p 16) (low32 x.regs[2]))
      (clamped (two x.ram p 16))) := by
  refine (src.ipLength ip).bind fun _ a => ?_
  refine (minLength D a.ip).bind fun _ b => ?_
  refine (maxLength D b.ip).bind fun _ c => ?_
  refine (clampLength D c.ip).weaken fun _ d => ?_
  refine ⟨d.ip,?_,?_,?_,d.ram.trans (c.ram.trans (b.ram.trans a.ram))⟩
  · rw [d.mask,c.mask,b.mask,b.field,a.value,a.keep 8 (by decide) (by decide),
      b.keep 2 (by decide) (by decide),a.keep 2 (by decide) (by decide)]
    rfl
  · rw [d.tcp,c.field,b.field,a.value]
  · exact (((a.keep.mono (by simp)).trans (b.keep.mono (by simp))).trans
      (c.keep.mono (by simp))).trans d.keep

def allChecks (m : Ram) (p : Addr) (len : Word) : Word :=
  let n := two m p 16
  offsetMask (lengthMask (headerDiff m p) n len) (clamped n) (dataOffset m p)

def checkPCs := headerPCs ++ (lengthPCs ++ offsetPCs)

theorem Header.checks (src : Header D p x) (ip : x.pc = 0x207570) :
    Leaf D checkPCs x (Count x 0x207699 (allChecks x.ram p (low32 x.regs[2]))
      (clamped (two x.ram p 16))) := by
  refine (headerFields src ip).bind (qs := lengthPCs ++ offsetPCs) fun _ a => ?_
  refine ((a.header src).countLength a.ip).bind (qs := offsetPCs) fun _ b => ?_
  refine ((b.header (a.header src)).offsets b.ip).weaken fun _ c => ?_
  refine ⟨c.ip,?_,?_,?_,c.ram.trans (b.ram.trans a.ram)⟩
  · rw [c.value,b.mask,b.tcp,b.ram,a.ram,a.value,a.keep 2 (by decide) (by decide)]
    rfl
  · rw [c.keep 11 (by decide) (by decide),b.tcp,a.ram]
  · exact ((a.keep.mono (by simp)).trans b.keep).trans (c.keep.mono (by simp))

end Kernel.Proofs.Direct.IngressFilter
