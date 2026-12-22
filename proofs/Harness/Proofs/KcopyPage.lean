import Harness.Proofs.PageInstructions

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

structure HighPage (m : Ram) (a : Word) : Prop where
  lo : 2^32 ≤ a.toNat
  hi : a.toNat+4096 ≤ 2^38
  cells : ∀ j < 512, WordCell m (pageCell a j)

theorem HighPage.flow (h : HighPage (M r k) a) (fl : Flow r k l P) : HighPage (M r l) a :=
  ⟨h.lo,h.hi,fun j hj => (h.cells j hj).flow fl⟩

theorem HighPage.addr (h : HighPage m a) (lt : i < 512) :
    (pageCell a i).toNat = a.toNat + 8*i := addBound (by have := h.hi; omega)

theorem scaledEight (lt : i < 16384) : num i <<< 3 = num (8*i) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,num_small (by omega),Transfer.wordNat (by omega)]
  omega

theorem HighPage.virtual (h : HighPage m a) (lt : i < 512) :
    Direct.virtualAt a + (num i <<< 3) = Direct.virtualAt (pageCell a i) := by
  have := h.lo; have ad := h.addr lt
  rw [Direct.virtualAt,Direct.virtualAt,ite_eq_right (by omega),ite_eq_right (by omega),
    scaledEight (by omega),pageCell,BitVec.add_assoc,BitVec.add_comm Direct.directOffset,BitVec.add_assoc]

theorem HighPage.keep (h : HighPage (M r k) a) (fl : Flow r k l P)
    (off : ∀ x, RangeMask a 4096 x → ¬ P x) (lt : i < 512) :
    memLoad (M r l) (pageCell a i) 64 = memLoad (M r k) (pageCell a i) 64 := by
  apply (h.cells i lt).eq fl
  intro x hx; apply off; have := h.addr lt; unfold RangeMask at *; omega

def ApartPages (a b : Word) := a.toNat+4096 ≤ b.toNat ∨ b.toNat+4096 ≤ a.toNat

def PageCopy (m m' : Ram) (a b : Word) :=
  ∀ j < 512, memLoad m' (pageCell a j) 64 = memLoad m (pageCell b j) 64

private theorem pageWordStep (o : Ordinary r) (h : Reached r k root 0x206fd0)
    (map : ForkMap r k root slot) (out : HighPage (M r k) a) (inp : HighPage (M r k) b)
    (lt : i < 512) (cx : reg (stage r k) 1 = Direct.virtualAt a)
    (ax : reg (stage r k) 0 = Direct.virtualAt b) (dx : reg (stage r k) 2 = num i) :
    Reached r (k+5) root (if i+1 < 512 then 0x206fd0 else 0x206fe4) ∧
    reg (stage r (k+5)) 2 = num (i+1) ∧
    (∀ j, j ≠ 2 → j ≠ 6 → reg (stage r (k+5)) j = reg (stage r k) j) ∧
    Flow r k (k+5) (RangeMask (pageCell a i) 8) ∧
    memLoad (M r (k+5)) (pageCell a i) 64 = memLoad (M r k) (pageCell b i) 64 := by
  have rd := readPageWord o h map.map (inp.cells i lt) (by rw [ax,dx,inp.virtual lt])
  have pre : Flow r k (k+1) (fun _ => False) := .plain rd.still
  have ad := out.addr lt
  have wr := store206fd4 o rd.dest (map.still rd.still) ((out.cells i lt).flow pre)
    (by intro x hx hit; have : x.toNat < 0x21a00000 := hit.1.2; have := out.lo; unfold RangeMask at hx; omega)
    (by rw [rd.other 1 (by decide),rd.other 2 (by decide),cx,dx,out.virtual lt])
  have t : Changed r (k+2) root 0x206fdb 2 (reg (stage r (k+2)) 2 + 1) :=
    inc64Step o wr.dest 0x48 0xc2 (by decide) rfl rfl b206fd8
  have next : reg (stage r (k+3)) 2 = num (i+1) := by
    rw [t.val,wr.regs,rd.other 2 (by decide),dx,num_inc]
  obtain ⟨v,f⟩ := cmp64Imm32Step o t.dest 0x48 0xfa 512 (by decide) rfl rfl b206fdb
  have z : cc (stage r (k+4)) 5 = decide (i+1 < 512) := by
    rw [cc,f,cmpNe]
    change decide ((reg (stage r (k+3)) 2).toNat ≠ 512) = _
    rw [next,num_small (by omega),Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]; omega
  have br := Loop.branch o v.dest 0xec _ z b206fe2 (by decide)
  have done := br.dest; simp only [decide_eq_true_eq] at done
  have st := t.still.trans (v.still.trans br.still)
  refine ⟨done,by rw [br.regs,v.regs,next],?_,((Flow.plain rd.still).trans wr.flow).trans (.plain st),?_⟩
  · intro j n2 n6; rw [br.regs,v.regs,t.other j n2,wr.regs,rd.other j n6]
  · exact (((out.cells i lt).flow (pre.join wr.flow)).eq (P := fun _ => False)
      (.plain st) (fun _ _ => id)).trans (wr.val.trans rd.val)

theorem pageWordLoop (o : Ordinary r) (h : Reached r k root 0x206fd0)
    (map : ForkMap r k root slot) (out : HighPage (M r k) a) (inp : HighPage (M r k) b)
    (sep : ApartPages a b) (cx : reg (stage r k) 1 = Direct.virtualAt a)
    (ax : reg (stage r k) 0 = Direct.virtualAt b) (dx : reg (stage r k) 2 = num 0) (le : i ≤ 512) :
    Reached r (k+5*i) root (if i < 512 then 0x206fd0 else 0x206fe4) ∧
    reg (stage r (k+5*i)) 2 = num i ∧
    (∀ j, j ≠ 2 → j ≠ 6 → reg (stage r (k+5*i)) j = reg (stage r k) j) ∧
    Flow r k (k+5*i) (RangeMask a 4096) ∧
    ∀ j < i, memLoad (M r (k+5*i)) (pageCell a j) 64 = memLoad (M r k) (pageCell b j) 64 := by
  induction i with
  | zero => exact ⟨h,dx,fun _ _ _ => rfl,.refl,by intros; omega⟩
  | succ i ih =>
    obtain ⟨pc,x,g,fl,prev⟩ := ih (by omega)
    rw [ite_eq_left (by omega)] at pc
    have ad := out.addr (i := i) (by omega)
    have fm := map.flow fl (by
      intro x hx ha; have : x.toNat < 0x21a00000 := hx.1.2; have := out.lo; unfold RangeMask at ha; omega)
    obtain ⟨d,y,g',fl',eq⟩ := pageWordStep o pc fm (out.flow fl) (inp.flow fl) (i := i) (by omega)
      ((g 1 (by decide) (by decide)).trans cx) ((g 0 (by decide) (by decide)).trans ax) x
    rw [show k+5*(i+1) = k+5*i+5 by omega]
    refine ⟨d,y,fun j n2 n6 => (g' j n2 n6).trans (g j n2 n6),fl.trans (fl'.allow ?_),?_⟩
    · intro z hz; unfold RangeMask at *; omega
    intro j hj
    by_cases e : j = i
    · subst j; exact eq.trans (inp.keep fl (by intro z hz; unfold RangeMask ApartPages at *; omega) (by omega))
    have := out.addr (i := j) (by omega)
    exact (((out.cells j (by omega)).flow fl).eq fl' (by
      intro z hz; unfold RangeMask at *; omega)).trans (prev j (by omega))

theorem kcopy_page (o : Ordinary r) (h : Reached r k root 0x206f90)
    (ptr : reg (stage r k) 4 = sp) (top : Contains (M r k) sp ret)
    (room : Cell (M r k) (sp-8)) (low : ret.toNat < 2^32)
    (map : ForkMap r k root slot) (out : HighPage (M r k) a) (inp : HighPage (M r k) b)
    (sep : ApartPages a b) (di : reg (stage r k) 7 = a) (si : reg (stage r k) 6 = b) :
    ∃ l, OfilePutResult r k l root ret sp (ByteWrites sp a 4096) ∧ PageCopy (M r k) (M r l) a b := by
  have t : Pushed r k root 0x206f91 (sp-8) (reg (stage r k) 5) :=
    push o h (by rw [ptr]) room 0x55 (by unfold PushOpcode; decide) b206f90
  obtain ⟨d,st,cx,ax,dx,g⟩ := pageStartRegs o t.dest
  rw [t.regs 7 (by decide),di] at cx
  rw [t.regs 6 (by decide),si] at ax
  have start := (Flow.push t (sub8Bound room)).trans (.plain st)
  have := top.hi
  have fm := map.flow start (by
    intro x hx hs; have : 0x1a00000 ≤ x.toNat := hx.1.1; have := hs.2; omega)
  obtain ⟨done,_,regs,fl,copy⟩ := pageWordLoop o d fm (out.flow start) (inp.flow start) sep cx ax dx (Nat.le_refl 512)
  rw [ite_eq_right (Nat.lt_irrefl _)] at done
  have saved : Contains (M r (k+1+14+5*512)) (sp-8) (reg (stage r k) 5) := by
    apply flowContains fl (Contains.move ⟨t.keep room,t.top⟩ st.frame)
    intro i hi ha
    have := room.hi; have := out.lo; have := small_add (a := sp-8) (i := i) (by omega)
    unfold RangeMask at ha; omega
  have p := pop o done ((regs 4 (by decide) (by decide)).trans ((g 4 (by decide) (by decide) (by decide) (by decide)).trans t.ptr))
    saved 0x5d (by unfold PopOpcode; decide) (by decide) b206fe4
  have finish := leave o p.dest (p.ptr.trans (BitVec.sub_add_cancel sp 8))
    ((flowContains fl (stackTop start top) (by
      intro i hi ha; have := out.lo; have := small_add (a := sp) (i := i) (by omega)
      unfold RangeMask at ha; omega)).move p.below) low b206fe5
  have tail := p.still.trans finish.still
  refine ⟨_,⟨finish.dest,finish.val,?_,(start.join fl).trans (.plain tail)⟩,?_⟩
  · intro j hc n4
    by_cases eq : j = 5
    · subst j; exact (finish.other 5 (by decide)).trans p.val
    have n0 : j ≠ 0 := by rintro rfl; exact (by decide : ¬callee 0) hc
    have n1 : j ≠ 1 := by rintro rfl; exact (by decide : ¬callee 1) hc
    have n2 : j ≠ 2 := by rintro rfl; exact (by decide : ¬callee 2) hc
    have n6 : j ≠ 6 := by rintro rfl; exact (by decide : ¬callee 6) hc
    rw [finish.other j n4,p.regs j eq n4,regs j n2 n6,g j n0 n1 n2 eq,t.regs j n4]
  · intro j hj
    exact ((out.flow (start.join fl)).keep (P := fun _ => False) (.plain tail) (fun _ _ => id) hj).trans
      ((copy j hj).trans (inp.keep start (by
        intro x hx hs; have := inp.lo; have := hs.2; unfold RangeMask at hx; omega) hj))

end Channel
end JobChannel.HTTPS.Agent.Low
