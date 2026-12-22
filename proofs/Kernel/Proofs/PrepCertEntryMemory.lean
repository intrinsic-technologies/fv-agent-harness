import Kernel.Proofs.PrepMapStack

namespace Kernel.Proofs.Direct.PrepCert.Entry
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

abbrev Bank (m : Ram) := Backed m ⟨0x100000,0x3ff00000⟩

def save (x : View) : Ram :=
  let m := memStore x.ram 0x123fff0 x.regs[5]
  let m := memStore m 0x123ffe8 x.regs[15]
  let m := memStore m 0x123ffe0 x.regs[14]
  let m := memStore m 0x123ffd8 x.regs[13]
  let m := memStore m 0x123ffd0 x.regs[12]
  memStore m 0x123ffc8 x.regs[3]

def stack (l : Loader) (x : View) : Ram :=
  let m := memStore (save x) 0x123ff30 (PrepMap.spanLo ⟨l.info,52⟩)
  memStore m (0x123ff30+4) (PrepMap.spanHi ⟨l.info,52⟩)

structure Saved (x : View) (m : Ram) : Prop where
  rbp : memLoad m 0x123fff0 64 = x.regs[5]
  r15 : memLoad m 0x123ffe8 64 = x.regs[15]
  r14 : memLoad m 0x123ffe0 64 = x.regs[14]
  r13 : memLoad m 0x123ffd8 64 = x.regs[13]
  r12 : memLoad m 0x123ffd0 64 = x.regs[12]
  rbx : memLoad m 0x123ffc8 64 = x.regs[3]

structure AtHeader (l : Loader) (y : View) : Prop where
  pc : y.pc = 0x20a533
  sp : y.regs[4] = 0x123fef0
  bp : y.regs[5] = 0x123fff0
  r15 : y.regs[15] = l.info
  si : y.regs[6] = l.info
  ax : y.regs[0] = 0xffffffffffffffff
  stored : PrepMap.Stored y.ram 0x123ff30 ⟨l.info,52⟩
  backed : Bank y.ram
  ret : memLoad y.ram 0x123fff8 64 = 0x20034b

structure Post (l : Loader) (m : Ram) (y : View) : Prop extends AtHeader l y where
  frame : Frame PrepMap.OutsideStack m y.ram
  present : ∀ p, (peek m p).isSome → (peek y.ram p).isSome

variable {l : Loader} {w : InitialWorld} {e : PlatformEnv} {x y : View} {m r : Ram}

theorem save_backed (h : Bank x.ram) : Bank (save x) := by
  simp only [save]
  iterate 6 apply LoaderSpan.backed_store
  exact h

theorem stack_present (l : Loader) (x : View) (p : Addr) (h : (peek x.ram p).isSome) :
    (peek (stack l x) p).isSome := by
  simp only [stack,save]
  iterate 8 apply memStore_isSome
  exact h

theorem stack_write {a : Addr} {k : Nat} {v : BitVec k}
    (lo : 0x123fee0 ≤ a.toNat) (hi : a.toNat+k/8 ≤ 0x123fff8)
    (before : Frame PrepMap.OutsideStack m r) :
    Frame PrepMap.OutsideStack m (memStore r a v) := by
  refine Frame.afterWrite _ _ _ before (by omega) ?_
  intro p hp lower upper
  exact hp ⟨by omega,by omega⟩

theorem stack_frame (l : Loader) (x : View) :
    Frame PrepMap.OutsideStack x.ram (stack l x) := by
  simp only [stack,save]
  iterate 8 refine stack_write (by decide) (by decide) ?_
  exact Frame.refl _

theorem stack_stored (l : Loader) (x : View) :
    PrepMap.Stored (stack l x) 0x123ff30 ⟨l.info,52⟩ :=
  PrepMap.stored (save x) 0x123ff30 ⟨l.info,52⟩ (by decide)

theorem stack_saved (l : Loader) (x : View) : Saved x (stack l x) := by
  constructor <;> direct_readback [stack,save]

theorem Post.loader (h : Post l m y) (hl : l.Valid w e m) : l.Valid w e y.ram :=
  PrepMap.valid_stack hl h.frame

end Kernel.Proofs.Direct.PrepCert.Entry
