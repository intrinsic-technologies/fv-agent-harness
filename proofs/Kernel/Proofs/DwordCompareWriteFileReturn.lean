import Kernel.Proofs.DwordCompareWriteSource
import Kernel.Proofs.ColdGuardRngWriteReturn

namespace Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.FsRun (RuntimeTables TableBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {i : Fin 16} {s ret v : Addr} {x y z u : View}
  {k : Fin 128} {m : Ram}

def checkCost (v : Addr) : Nat := if noAdvance v then 2 else 4

def finalPos (x : View) (k : Fin 128) (v : Addr) :=
  if noAdvance v then filePos x.ram k else filePos x.ram k + v

def fileResult (x : View) (k : Fin 128) (v : Addr) (m : Ram) :=
  if noAdvance v then m else setPosition m k (filePos x.ram k + v)

def retained (s : Addr) (k : Fin 128) (p : Addr) :=
  Window (s+80).toNat 32 p ∨ Window ((ofileAddr k.val).toNat+16) 8 p

theorem checkResult (pc : z.pc = 0x20283e) (ptr : z.regs[14] = ofileAddr k.val)
    (ax : z.regs[0] = v) (ram : z.ram = m) (pos : position m k = filePos x.ram k) :
    Cert (checkCost v) z (AtExit z k (fileResult x k v m)) := by
  have test := checkWritten pc
  rw [ax] at test
  unfold checkCost fileResult
  by_cases skip : noAdvance v = true
  · rw [ite_eq_left skip] at test
    rw [ite_eq_left skip,ite_eq_left skip]
    refine test.weaken ?_
    intro u q
    exact ⟨q.pc,q.regs,q.ram.trans ram,by rw [q.ram]; exact Frame.refl _,
      by rw [q.ram]; exact fun _ => id⟩
  rw [ite_eq_right skip] at test
  rw [ite_eq_right skip,ite_eq_right skip]
  refine test.bind (m := 2) ?_
  intro u b
  refine (advance (k := k) b.pc (by rw [b.regs,ptr])).weaken ?_
  intro t a
  refine ⟨a.pc,a.regs.trans b.regs,?_,?_,?_⟩
  · rw [a.ram,advanceRam,b.regs,b.ram,ram,pos,ax]
  · rw [← b.ram]; exact a.frame
  · rw [← b.ram]; exact a.present

theorem FileEntry.positionReturn (h : FileEntry x i s ret k y)
    (fr : Frame (retained s k) y.ram m) : position m k = filePos x.ram k := by
  refine Eq.trans ?_ h.pos
  have := ofileAddr_bounds k.isLt
  apply fr.load
  exact Inside.plus (k := 16) (by omega) (by omega) (fun _ lo hi => .inr ⟨lo,hi⟩)

theorem FileEntry.afterReturn (h : FileEntry x i s ret k y) (call : Caller i (s+80) ret x)
    (q : ColdGuardWrite.Returned y (s-64) v m z)
    (fr : Frame (retained s k) y.ram m)
    (keep : ∀ p, (peek y.ram p).isSome → (peek m p).isSome)
    (a : AtExit z k (fileResult x k v m) u) : Carried x (s+80) ret u := by
  refine ⟨by rw [a.regs,q.sp,deepTop],?_,?_,?_,?_,?_⟩
  · apply h.saved.frame call.area
    have first : Frame (Window (s+80).toNat 32) y.ram z.ram := by
      rw [q.ram]
      exact fr.mono fun _ hp => .inl hp
    apply first.trans
    apply a.frame.mono
    intro p hp
    have := call.area.lo
    have := ofileAddr_bounds k.isLt
    unfold Window at *
    omega
  · rw [a.regs,q.regs 12 (by decide) (by decide),h.r12]
  · rw [a.regs,q.regs 13 (by decide) (by decide),h.r13]
  · rw [a.regs,q.regs 15 (by decide) (by decide),h.r15]
  intro p hp
  apply a.present
  rw [q.ram]
  exact keep p (h.present p hp)

structure FileDone (x : View) (s ret : Addr) (k : Fin 128) (v : Addr) (m : Ram) (u : View) : Prop where
  out : ABI x (s+80) ret v u
  ram : u.ram = fileResult x k v m
  frame : Frame (outsideOffset k) m u.ram
  pos : position u.ram k = finalPos x k v
  present : ∀ p, (peek m p).isSome → (peek u.ram p).isSome

theorem FileEntry.finish (h : FileEntry x i s ret k y) (call : Caller i (s+80) ret x)
    (q : ColdGuardWrite.Returned y (s-64) v m z)
    (fr : Frame (retained s k) y.ram m)
    (keep : ∀ p, (peek y.ram p).isSome → (peek m p).isSome) :
    Cert (checkCost v+4) z (FileDone x s ret k v m) := by
  have ptr := (q.regs 14 (by decide) (by decide)).trans h.ptr
  have pos := h.positionReturn fr
  refine (checkResult (x := x) (k := k) q.pc ptr q.ax q.ram pos).bind ?_
  intro u a
  have held := h.afterReturn call q fr keep a
  refine (held.finish call a.pc (by rw [a.regs,q.ax] : u.regs[0] = v)).weaken ?_
  rintro t ⟨out,eq⟩
  refine ⟨out,eq.trans a.ram,?_,?_,?_⟩
  · rw [eq,← q.ram]; exact a.frame
  · rw [eq,a.ram,fileResult,finalPos]
    split
    · exact pos
    exact positionSet _ _ _
  rw [eq,← q.ram]
  exact a.present

theorem FileDone.tables (h : FileDone x s ret k v m u) (inv : RuntimeTables w m) :
    RuntimeTables w u.ram :=
  inv.fields (h.frame.mono fun _ => outsideOffset.tables k) (fun p _ _ => h.present p)

theorem FileDone.channels (h : FileDone x s ret k v m u) :
    Direct.FsRun.SameChannels m u.ram :=
  Direct.FsRun.TableBytes.channels (h.frame.mono fun _ => outsideOffset.tables k)

end Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
