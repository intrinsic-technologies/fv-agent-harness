import Harness.Proofs.ForkContext

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
namespace Channel
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open _root_.JobChannel.HTTPS.Agent.Low.Dispatch (procAddr_val)
open _root_.JobChannel.HTTPS.Agent.Pipes (small_add Stationary)
variable {root ret sp : Word} {r : KernelRun} {k l : Nat} {P : Word → Prop}
variable {m m' : Ram} {slot : Fin 16}
open ForkBytes Dispatch
open Sched (M R)
variable {a b p q x y : Word} {i j n u : Nat} {src dst : Fin 16}

def cr3Addr (s : Fin 16) := (num s.val <<< 3) + 0x20d120
def cr3Word (m : Ram) (s : Fin 16) := memLoad m (cr3Addr s) 64
def inodeRefsAddr (cwd : BitVec 32) : Word :=
  BitVec.ofInt 64 ((cwd.setWidth 64).toInt * (8296 : Word).toInt) + 0x222b00
def cwdWord (m : Ram) (s : Fin 16) := memLoad m (fieldAt s 724) 32
def refsAddr (m : Ram) (s : Fin 16) := inodeRefsAddr (cwdWord m s)
structure InodeCell (m : Ram) (a : Word) : Prop where
  lo : 0x222b00 ≤ a.toNat
  hi : a.toNat + 4 ≤ 0x1200000
  wr : Writable m a 4

theorem InodeCell.flow (h : InodeCell (M r k) a) (fl : Flow r k l P) : InodeCell (M r l) a := by
  refine ⟨h.lo,h.hi,⟨⟨h.wr.lo,h.wr.hi,?_⟩,h.wr.safe⟩⟩
  intro j hj
  have := h.hi
  exact fl.live _ (.inl (by rw [small_add (by omega)]; omega)) (h.wr.live j hj)

theorem pidInc (v : BitVec 32) : (((v.setWidth 64 + 1).setWidth 32).setWidth 64).setWidth 32 = v+1 := by
  rw [lo_of_setWidth64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth,BitVec.toNat_add,show (1 : Word).toNat = 1 by decide,show (1 : BitVec 32).toNat = 1 by decide]
  omega

theorem readParent32 (o : Ordinary r) (h : Reached r k root p)
    (live : LiveTables (M r k)) (bx : reg (stage r k) 3 = Roles.procAddr src)
    (off : Nat) (hi : off+4 ≤ 912)
    (code : Slice p (0x8b :: (AddrMode.base 3 (.d32 (BitVec.ofNat 32 off))).modrm 0 ::
      (AddrMode.base 3 (.d32 (BitVec.ofNat 32 off))).tail))
    (hv : (AddrMode.base 3 (.d32 (BitVec.ofNat 32 off))).Valid)
    (e : (BitVec.ofNat 32 off).signExtend 64 = num off) :
    Changed r k root (p+6) 0 ((memLoad (M r k) (fieldAt src off) 32).setWidth 64) := by
  have := fieldNat (i := off) src (by omega)
  have t : Changed r k root (p+6) 0 (num (ramReadU32 (M r k) (fieldAt src off)).toNat) :=
    load32LowStep o h 0 (.base 3 (.d32 (BitVec.ofNat 32 off))) hv rfl rfl code
      (a := fieldAt src off)
      (by change reg (stage r k) 3 + (BitVec.ofNat 32 off).signExtend 64 = _; rw [bx,e]; rfl)
      (live.backed (by omega) (by omega))
  rwa [num_word_eq_memLoad32] at t

theorem writeChild64 (o : Ordinary r) (h : Reached r k root p)
    (am : AddrMode) (hv : am.Valid) (hx : 0 = am.rexX) (hb : 1 = am.rexB)
    (code : Slice p (0x49 :: 0x89 :: am.modrm 0 :: am.tail))
    (eq : am.addr (stage r k) (p + num (3 + am.tail.length)) = a)
    (wr : Writable (M r k) a 8) (hi : a.toNat + 8 ≤ 0x1200000) :
    Wrote r k root (p + num (3 + am.tail.length)) a (reg (stage r k) 0) :=
  wrote (by omega) (by decide) (by decide) (store64Step o h 0x49 (by decide) 0 am hv hx hb code eq wr hi
    (by intro i le; unfold RangeMask; rw [small_add (by omega)]; omega))

theorem cr3Addr_bounds (s : Fin 16) :
    0x20d000 ≤ (cr3Addr s).toNat ∧ (cr3Addr s).toNat + 8 ≤ 0x20d200 := by
  revert s
  decide

theorem slot_pml4 (o : Ordinary r) (h : Reached r k root 0x2050b0)
    (ptr : reg (stage r k) 4 = sp) (top : Contains (M r k) sp ret) (room : Cell (M r k) (sp-8))
    (di : reg (stage r k) 7 = num dst.val) (live : LiveTables (M r k)) (low : ret.toNat < 2^32) :
    SyscallResult r k (k+6) root ret sp (cr3Word (M r k) dst) (StackPart sp) := by
  have t := push o h (by rw [ptr]) room 0x55 (by unfold PushOpcode; decide) b2050b0
  have v : Changed r (k+1) root 0x2050b4 5 (reg (stage r (k+1)) 4) :=
    mov64RRStep o t.dest 0x48 0xe5 (by decide) rfl b2050b1
  have w : Changed r (k+2) root 0x2050b6 0 ((lo (stage r (k+2)) 7).setWidth 64) :=
    mov32RRStep o v.dest 0xf8 rfl b2050b4
  have idx : reg (stage r (k+3)) 0 = num dst.val := by
    rw [w.val,lo,v.other 7 (by decide),t.regs 7 (by decide),di]
    exact (by decide : ∀ s : Fin 16, ((num s.val).setWidth 32).setWidth 64 = num s.val) dst
  have pre := (Flow.push t (sub8Bound room)).trans (.plain (v.still.trans w.still))
  have bd : (cr3Addr dst).toNat + 8 ≤ 0x20d200 := (cr3Addr_bounds dst).2
  have rd : Changed r (k+3) root 0x2050be 0 (cr3Word (M r (k+3)) dst) :=
    load64Step o w.dest 0x48 (by decide) 0 (.abs (some 0) 3 0x20d120) (by decide) rfl rfl b2050b6
      (a := cr3Addr dst) (by change (reg (stage r (k+3)) 0 <<< 3) + _ = _; rw [idx]; rfl)
      ((live.flow pre).backed (cr3Addr_bounds dst).1 (by omega))
  have p := pop o rd.dest (by rw [rd.other 4 (by decide),w.other 4 (by decide),v.other 4 (by decide),t.ptr])
    (Contains.move ⟨t.keep room,t.top⟩ (v.still.trans (w.still.trans rd.still)).frame)
    0x5d (by unfold PopOpcode; decide) (by decide) b2050be
  have tail := rd.still.trans p.still
  have last := leave o p.dest (p.ptr.trans (BitVec.sub_add_cancel sp 8))
    (stackTop (pre.trans (.plain tail)) top) low b2050bf
  refine ⟨last.dest,last.val,?_,?_,pre.trans (.plain (tail.trans last.still))⟩
  · exact (last.other 0 (by decide)).trans ((p.regs 0 (by decide) (by decide)).trans (rd.val.trans
      (keepLoad pre (cr3Addr dst) 64 (by omega) (by intro x hx hs; have := hs.1; unfold RangeMask at hx; omega))))
  · intro j hc n4
    by_cases e : j = 5
    · subst j; exact (last.other 5 (by decide)).trans p.val
    have n0 : j ≠ 0 := by rintro rfl; exact (by decide : ¬callee 0) hc
    rw [last.other j n4,p.regs j e n4,rd.other j n0,w.other j n0,v.other j e,t.regs j n4]

theorem readCr3 (o : Ordinary r) (h : Reached r k root 0x201548)
    (g : ForkRegs r k sp x y dst src) (room : Space (M r k) sp 2) (live : LiveTables (M r k)) :
    Reached r (k+8) root 0x201550 ∧ ForkRegs r (k+8) sp x y dst src ∧
    Flow r k (k+8) (StackPart sp) ∧ reg (stage r (k+8)) 0 = cr3Word (M r k) dst := by
  have mv : Changed r k root 0x20154b 7 ((lo (stage r k) 14).setWidth 64) :=
    mov32RRRexStep o h 0x44 0xf7 (by decide) rfl b201548
  have gm := g.change mv (by decide)
  have di : reg (stage r (k+1)) 7 = num dst.val := by
    rw [mv.val,lo,g.r14]
    exact (by decide : ∀ s : Fin 16, ((num s.val).setWidth 32).setWidth 64 = num s.val) dst
  have pre : Flow r k (k+1) (StackPart sp) := .plain mv.still
  have c := call o mv.dest (by rw [gm.sptr]) (pre.cell room.fst) 0x3b60 b20154b (by decide)
  have bd := sub8Bound room.fst
  have fl := pre.trans (Flow.push c bd)
  have res := slot_pml4 o c.dest c.ptr ⟨c.keep (pre.cell room.fst),c.top⟩ (fl.cell room.rest.fst)
    ((c.regs 7 (by decide)).trans di) (live.flow fl) (by decide)
  have hi : (cr3Addr dst).toNat + 8 ≤ 0x20d200 := (cr3Addr_bounds dst).2
  exact ⟨res.dest,gm.call c (P := StackPart (sp-8)) ⟨res.dest,res.rsp,res.callee,res.flow⟩,
    fl.trans (res.flow.allow fun _ hs => ⟨hs.1,by have := hs.2; omega⟩),
    res.rax.trans (keepLoad fl (cr3Addr dst) 64 (by omega) (by
      intro x hx hs; have := hs.1; unfold RangeMask at hx; omega))⟩

end Channel
end JobChannel.HTTPS.Agent.Low
