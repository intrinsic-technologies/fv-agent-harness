import Kernel.Proofs.ColdGuardRngWriteGapExit
import Kernel.Proofs.ColdGuardRngWriteLoopSites

namespace Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def setup (m : Ram) (x : View) (s : Addr) (i : Nat) : Ram :=
  let m := memStore m (s+48) (inodeAddr i + 8)
  let m := memStore m (s+64) x.regs[6]
  let m := memStore m (s+72) x.regs[1]
  memStore m (s+24) (bump poolWords)

structure Locals (x : View) (s : Addr) (i : Nat) (m : Ram) : Prop where
  limit : memLoad m (s+24) 64 = bump poolWords
  buf : memLoad m (s+32) 64 = x.regs[2]
  sizePtr : memLoad m (s+48) 64 = inodeAddr i + 8
  pos : memLoad m (s+64) 64 = x.regs[6]
  len : memLoad m (s+72) 64 = x.regs[1]
  scale : memLoad m (s+80) 64 = bump (8296*i)
  words : Words x s m

structure LoopRegs (x : View) (s : Addr) (k : Nat) (y : View) : Prop
    extends GapRegs x s y where
  done : y.regs[12] = bump k
  limit : y.regs[15] = bump poolWords

structure Loop (x : View) (s : Addr) (i k : Nat) (y : View) : Prop
    extends LoopRegs x s k y where
  pc : y.pc = 0x2035cb
  locals : Locals x s i y.ram

def live (s p : Addr) : Prop :=
  Window (s.toNat+24) 120 p ∧ ¬ Window (s.toNat+40) 8 p ∧ ¬ Window (s.toNat+56) 8 p

variable {w : InitialWorld} {x y z : View} {s : Addr} {i k : Nat} {m r : Ram}

theorem Locals.frame (h : Locals x s i m) (st : Stack s) (f : Frame (live s) m r) :
    Locals x s i r := by
  have lo := st.lo
  have hi := st.hi
  have get (j : Nat) (lb : 24 ≤ j) (ub : j+8 ≤ 144)
      (a : j+8 ≤ 40 ∨ 48 ≤ j) (b : j+8 ≤ 56 ∨ 64 ≤ j) :
      memLoad r (s+bump j) 64 = memLoad m (s+bump j) 64 := by
    apply f.load
    apply Inside.plus (by omega) (by omega)
    intro p l u
    unfold live Window
    omega
  refine ⟨(get 24 (by decide) (by decide) (by decide) (by decide)).trans h.limit,
    (get 32 (by decide) (by decide) (by decide) (by decide)).trans h.buf,
    (get 48 (by decide) (by decide) (by decide) (by decide)).trans h.sizePtr,
    (get 64 (by decide) (by decide) (by decide) (by decide)).trans h.pos,
    (get 72 (by decide) (by decide) (by decide) (by decide)).trans h.len,
    (get 80 (by decide) (by decide) (by decide) (by decide)).trans h.scale,
    h.words.frame st (f.mono ?_)⟩
  intro p hp
  unfold Window at hp
  unfold live Window
  omega

theorem setup_locals (h : GapExit w x s i y) (st : Stack s)
    (ret : memLoad x.ram (s+136) 64 = 0x20283e) : Locals x s i (setup y.ram x s i) := by
  have bound := st.hi
  constructor
  case words =>
    apply (h.words st ret).frame st
    unfold setup
    repeat' first
      | exact Frame.refl _
      | (refine Frame.afterWrite _ _ _ ?_ ?_ ?_
         case refine_2 => simp [BitVec.toNat_add]; omega
         case refine_3 => simp [Window,BitVec.toNat_add]; intros; omega)
  all_goals
    unfold setup
    simp (disch := (unfold Separate; simp [BitVec.toNat_add]; omega)) only
      [word64_at,read_past,h.buffer st,h.base st]

theorem setup_frame (m : Ram) (x : View) (i : Nat) (st : Stack s) :
    Frame (fun p => ¬ Window s.toNat 136 p) m (setup m x s i) := by
  have bound := st.hi
  unfold setup
  repeat' first
    | exact Frame.refl _
    | (refine Frame.afterWrite _ _ _ ?_ ?_ ?_
       case refine_2 => simp [BitVec.toNat_add]; omega
       case refine_3 => simp [Window,BitVec.toNat_add]; intros; omega)

theorem setup_keep (m : Ram) (x : View) (s : Addr) (i : Nat) :
    ∀ p, (peek m p).isSome → (peek (setup m x s i) p).isSome := by
  intro p hp
  unfold setup
  iterate 4 apply memStore_isSome
  exact hp

theorem layout_read (st : Stack s) (layout : LayoutWord m) (v : Addr) :
    memLoad (memStore m (s+48#64) v) 0x20d008#64 64 = bump (43*2^30) := by
  have := st.lo
  have := st.hi
  rw [read_past _ _ _ _ _ (by unfold Separate; simp [BitVec.toNat_add]; omega)]
  exact layout

theorem selectWords (v : Addr) (h : v = bump (43*2^30)) :
    (if condHolds 2#4 (cmpSpec (v >>> 18) 0x40000#64) then v >>> 18 else 0x40000#64) =
      bump poolWords := by
  subst v
  decide +kernel

theorem prepare (h : GapExit w x s i y) (st : Stack s) (layout : LayoutWord y.ram) :
    Cert 13 y (fun z => z.pc = 0x2035cb ∧ LoopRegs x s 0 z ∧ z.ram = setup y.ram x s i) := by
  have scale : memLoad y.ram (s+80#64) 64 = BitVec.ofNat 64 (8296*i) := h.base st
  have read := layout_read st layout (inodeAddr i + 8#64)
  have select := selectWords _ read
  apply Cert.atPc h.pc
  slot_step ip20353f with [h.bp,BitVec.add_assoc,scale]
  · exact st.inputs.sub 80 8 (by decide)
  slot_step ip203543 with [Direct.FsRecovery.Inode.size_ea]
  slot_step ip20354a with [h.bp,BitVec.add_assoc]
  · exact st.area.sub 48 8 (by decide)
  slot_step ip20354e with []
  · refine ⟨by decide,by decide,fun p a b => Records.input ?_⟩
    change 0x20d008 ≤ p.toNat at a
    change p.toNat < 0x20d008+8 at b
    unfold Records
    omega
  slot_step ip203555 with []
  slot_step ip203559 with [Direct.IngressFilter.cmpRax]
  slot_step ip20355f with []
  slot_step ip203565 with [select]
  slot_step ip203569 with [Direct.PrepCert.Form.xor32X]
  slot_step ip20356c with [h.bp,h.bx,BitVec.add_assoc]
  · exact st.area.sub 64 8 (by decide)
  slot_step ip203570 with [h.bp,h.r14,BitVec.add_assoc]
  · exact st.area.sub 72 8 (by decide)
  slot_step ip203574 with [h.bp,BitVec.add_assoc]
  · exact st.area.sub 24 8 (by decide)
  refine Cert.jump ip203578 0x2035cb (by decide +kernel) (by decide) rfl ?_
  refine .done ⟨rfl,⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩,?_⟩
  · simpa using h.sp
  · simpa using h.bp
  · simpa using h.bx
  · simpa using h.r14
  · intro j hj high
    simpa (disch := omega) using h.upper j hj high
  · simp [bump]
  · first | (simp; done) | simp [select]
  · first | rfl | simp [setup,select]

theorem startLoop (h : GapExit w x s i y) (st : Stack s) (old : State w x.ram)
    (ret : memLoad x.ram (s+136) 64 = 0x20283e) :
    Cert 13 y (fun z => Loop x s i 0 z ∧ Frame (offPool w s 136) x.ram z.ram ∧
      ∀ p, (peek x.ram p).isSome → (peek z.ram p).isSome) := by
  refine (prepare h st (h.state st old).layout).weaken ?_
  rintro z ⟨pc,regs,mem⟩
  refine ⟨⟨regs,pc,?_⟩,?_,?_⟩
  · rw [mem]; exact setup_locals h st ret
  · rw [mem]
    exact (h.outside st).trans ((setup_frame y.ram x i st).mono fun _ hp => hp.1)
  · rw [mem]
    exact fun p hp => setup_keep _ _ _ _ _ (h.backed p hp)

end Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
