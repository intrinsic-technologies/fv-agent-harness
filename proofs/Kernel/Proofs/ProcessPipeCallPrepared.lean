import Kernel.Proofs.ProcessPipeCallReadBody

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.PrepCopy.Pipe (delta countAddr)
open Kernel.Proofs.Direct.SlotModel
open Kernel.Proofs.Direct.SlotModel.SysRead hiding before_pipe probe branch
open Kernel.Proofs.Direct.SlotModel.SysTransition (phys_kstack)
open Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead
  (before_pipe probe branch)
open Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.SysRead
  (buffer_ringTameP)
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

variable {w : InitialWorld} {C : Prop} {i p : Fin 16} {j : Fin 128}
  {s ret : Addr} {x : View}

structure Prepared (i p : Fin 16) (s ret : Addr) (x z : View) : Prop where
  pc : z.pc = 0x20264f
  sp : z.regs[4] = s
  words : Direct.UserCopy.Words (s+8) ret x z.ram
  reg : z.regs[12] = countAddr p
  len : z.regs[3] = bump (amount x p)
  bytes : ReadBytes i p x (amount x p) z.ram
  frame : Frame (outside s i) x.ram z.ram
  enough : amount x p ≤ (PrepCopy.Pipe.count z.ram p).toNat

theorem prepareTrack (hw : valid w) (Ci : C → i ≠ 0) (h : Caller s ret x)
    (st : Stack s) (ctx : Resident x.ram i) (arg : x.regs[7] = proc .pinned i)
    (used : Used i x j) (kind : tag x.ram j = 3) (obj : (object x.ram j).toNat = p.val)
    (nz : x.regs[1] ≠ 0) (ne : available x.ram p ≠ 0)
    (ok : permitted x i (amount x p) = 0) :
    ∃ cost, Track w C x.ram i x.regs[2] (amount x p) cost x (Prepared i p s ret x) := by
  obtain ⟨d,fd,slot⟩ := used.lookup
  obtain ⟨k,run⟩ := Secure.guardPipeX h st ctx arg (delta p) (bump (amount x p))
  have pos := amount_pos nz ne
  have cap := amount_le x p
  obtain ⟨cost,copy⟩ := copyTrack hw Ci st ctx x.regs[2] cap
  refine ⟨22+(4+checks (tag x.ram j))+(7+(2+(k+((4+(7*amount x p+4))+cost)))),?_⟩
  refine HighCert.ATrackC.bind (HighCert.ATrackC.ofStack
    (branch (j := j) h st arg fd slot) phys_kstack) ?_
  rintro y ⟨pc,args⟩
  rw [kind] at pc
  refine HighCert.ATrackC.bind (HighCert.ATrackC.ofStack
    (probe h st pc args nz obj) phys_kstack) ?_
  intro a pa
  refine HighCert.ATrackC.bind (HighCert.ATrackC.ofStack (before_pipe pa ne) phys_kstack) ?_
  intro u gu
  refine HighCert.ATrackC.bind (HighCert.ATrackC.ofStack (run gu) phys_kstack) ?_
  intro v g
  change Guarded false s ret (delta p) (bump (amount x p)) (permitted x i (amount x p)) x v at g
  rw [ok] at g
  refine HighCert.ATrackC.bind
    (HighCert.ATrackX.toC (buffer_ringTameP (p := p) (n := amount x p) h st arg pos cap g)) ?_
  rintro y' ⟨b,ring⟩
  refine (copy b.pc b.src).weaken ?_
  intro z c
  have post := c.post st b.src
  have fr := b.outside st post
  refine ⟨post.pc.trans (ite_eq_left ok),post.sp,b.words_after h st post,
    post.r12.trans b.ptrReg,post.bx.trans b.bx,readCopy st ctx g b ring c cap ok,fr,?_⟩
  have := PrepCopy.Pipe.count_nat p
  have cnt : PrepCopy.Pipe.count z.ram p = PrepCopy.Pipe.count x.ram p :=
    fr.load (a := countAddr p) (n := 32) ⟨by omega,by omega,fun _ _ _ => st.low i (by omega)⟩
  rw [cnt]
  exact Nat.min_le_left _ _

end Kernel.Proofs.Direct.ProcessPipeCall
