import Harness.Proofs.ForkInstructions
import Harness.Proofs.SchedOps
import Harness.Proofs.KernelMemcpy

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

structure LowSpan (m : Ram) (a : Word) (n : Nat) : Prop where
  lo : 4096 ≤ a.toNat
  hi : a.toNat + n ≤ 0x1200000
  live : ∀ j < n, (m[a + num j]?).isSome

theorem LowSpan.flow (h : LowSpan (M r k) a n) (fl : Flow r k l P) : LowSpan (M r l) a n :=
  ⟨h.lo,h.hi,fun j hj => fl.live _ (.inl (by
    have := h.hi; unfold num; rw [small_add (by omega)]; omega)) (h.live j hj)⟩

theorem LowSpan.write (h : LowSpan m a n) (lt : i < n) : Writable m (a + num i) 1 := by
  have := h.hi
  have := h.lo
  have ad : (a + num i).toNat = a.toNat + i := small_add (by omega)
  refine ⟨⟨by omega,by unfold ceiling; omega,?_⟩,?_⟩
  · intro j hj; rw [show j = 0 by omega,show a + num i + BitVec.ofNat 64 0 = a + num i from BitVec.add_zero _]
    exact h.live _ lt
  · intro j hj hit
    have := small_add (a := a + num i) (i := j) (by omega)
    have : 0x1a00000 ≤ (a + num i + BitVec.ofNat 64 j).toNat := hit.1
    omega

theorem procSpan (live : LiveTables m) (s : Fin 16) (off n : Nat) (bound : off+n ≤ 912) :
    LowSpan m (Roles.procAddr s + num off) n := by
  have ea : (Roles.procAddr s + num off).toNat = _ := procOffset s off (by omega)
  refine ⟨by omega, by omega, ?_⟩
  intro j hj
  have h : (Roles.procAddr s + num off + num j).toNat = _ := small_add (by omega)
  exact live _ (by omega) (by omega)

theorem fxSpan (live : LiveTables m) (s : Fin 16) : LowSpan m (Roles.procAddr s) 512 := by
  have h := procSpan live s 0 512 (by decide)
  rwa [show Roles.procAddr s + num 0 = Roles.procAddr s from BitVec.add_zero _] at h

structure ByteArgs (m : Ram) (copy : Bool) (a b : Word) (n : Nat) : Prop where
  target : LowSpan m a n
  source : copy = true → LowSpan m b n
  sep : copy = true → a.toNat+n ≤ b.toNat ∨ b.toNat+n ≤ a.toNat
  clear : copy = false → b = 0
  pos : 0 < n
  cap : n ≤ 512

variable {c : Bool}

theorem ByteArgs.flow (h : ByteArgs (M r k) c a b n) (fl : Flow r k l P) :
    ByteArgs (M r l) c a b n :=
  ⟨h.target.flow fl,fun t => (h.source t).flow fl,h.sep,h.clear,h.pos,h.cap⟩

def byteValue (m : Ram) (c : Bool) (b : Word) (i : Nat) : BitVec 8 :=
  if c then memLoad m (b + num i) 8 else 0

def bytePC (c : Bool) : Word := if c then 0x206e70 else 0x206f00
def bytePop (c : Bool) : Word := if c then 0x206e80 else 0x206f0c
def byteFn (c : Bool) : Word := if c then 0x206e60 else 0x206ef0
def ByteWrites (sp a : Word) (n : Nat) (x : Word) := StackPart sp x ∨ RangeMask a n x

theorem ByteArgs.read (args : ByteArgs (M r k) c a b n) (fl : Flow r k l (ByteWrites sp a n))
    (lt : i < n) : byteValue (M r l) c b i = byteValue (M r k) c b i := by
  cases c
  · rfl
  have := (args.source rfl).hi
  have := args.sep rfl
  have ad : (b + num i).toNat = b.toNat + i := small_add (by omega)
  apply flowMemLoadEq fl _ _ (by omega)
  intro j hj bad
  have := small_add (a := b + num i) (i := j) (by omega)
  unfold ByteWrites StackPart RangeMask at bad; omega

private theorem byteStep (o : Ordinary r) (h : Reached r k root (bytePC c))
    (args : ByteArgs (M r k) c a b n) (lt : i < n)
    (ax : reg (stage r k) 0 = a) (si : reg (stage r k) 6 = b)
    (cx : reg (stage r k) 1 = num i) (dx : reg (stage r k) 2 = num n) :
    ∃ l, Reached r l root (if i+1 < n then bytePC c else bytePop c) ∧
      reg (stage r l) 1 = num (i+1) ∧
      (∀ j, j ≠ 1 → j ≠ 7 → reg (stage r l) j = reg (stage r k) j) ∧
      Flow r k l (RangeMask (a + num i) 1) ∧
      memLoad (M r l) (a + num i) 8 = byteValue (M r k) c b i := by
  have cap := args.cap
  have := args.target.hi
  have ad : (a + num i).toNat = a.toNat + i := small_add (by omega)
  have mask : ∀ j < 1, RangeMask (a + num i) 1 (a + num i + BitVec.ofNat 64 j) := by
    intro j hj; unfold RangeMask; rw [small_add (by omega)]; omega
  cases c
  · obtain ⟨d,regs,fl,after⟩ := store8RexStep (p := 0x206f00) o h 0x40 (by decide) 6
      (.sib 0 (some 1) 0 .none) (by decide) rfl rfl b206f00
      (by change reg (stage r k) 0 + (reg (stage r k) 1 <<< 0) + 0 = _
          rw [ax,cx,BitVec.shiftLeft_zero]; exact BitVec.add_zero _)
      (args.target.write lt) (by omega) mask
    have d1 := Transfer.op6e78 (p := 0x206f04) o d b206f04
    obtain ⟨d2,f⟩ := Transfer.op6e7b o d1.dest b206f07
    have nxt : reg (stage r (k+2)) 1 = num (i+1) := by
      rw [d1.val,regs,cx,num_inc]
    have go : cc (stage r (k+3)) 5 = decide (i+1 < n) := by
      rw [cc,f,cmpNe,nxt,d1.other 2 (by decide),regs,dx,num_small (by omega),num_small (by omega),
        Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
      omega
    have d3 := Loop.branch (p := 0x206f0a) o d2.dest 0xf4 _ go b206f0a (by decide)
    have st := d1.still.trans (d2.still.trans d3.still)
    refine ⟨k+4,?_,by rw [d3.regs,d2.regs,nxt],?_,fl.trans (.plain st),?_⟩
    · have z := d3.dest; simp only [decide_eq_true_eq] at z; exact z
    · intro j n1 n7; rw [d3.regs,d2.regs,d1.other j n1,regs]
    · refine (stillMemLoadEq st _ 8 (by omega)).trans ((memLoad_after_store_self after (by omega) (by decide) (by decide)).trans ?_)
      change (reg (stage r k) 6).setWidth 8 = 0
      rw [si,args.clear rfl]; rfl
  · have load : Changed r k root 0x206e74 7 ((memLoad (M r k) (b + num i) 8).setWidth 64) :=
      movzblStep o (p := 0x206e70) h 7 (.sib 6 (some 1) 0 .none) (by decide) rfl rfl
        (by constructor; decide; decide; kernel_rfl)
        (by change reg (stage r k) 6 + (reg (stage r k) 1 <<< 0) + 0 = _
            rw [si,cx,BitVec.shiftLeft_zero]; exact BitVec.add_zero _)
        ((args.source rfl).write lt).toBacked
    obtain ⟨d,regs,fl,after⟩ := store8RexStep (p := 0x206e74) o load.dest 0x40 (by decide) 7
      (.sib 0 (some 1) 0 .none) (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
      (by change reg (stage r (k+1)) 0 + (reg (stage r (k+1)) 1 <<< 0) + 0 = _
          rw [load.other 0 (by decide),load.other 1 (by decide),ax,cx,BitVec.shiftLeft_zero]; exact BitVec.add_zero _)
      ((args.target.flow (P := fun _ => False) (.plain load.still)).write lt) (by omega) mask
    have d1 := Transfer.op6e78 (p := 0x206e78) o d (by constructor; decide; decide; kernel_rfl)
    obtain ⟨d2,f⟩ := Transfer.op6e7b o d1.dest (by constructor; decide; decide; kernel_rfl)
    have nxt : reg (stage r (k+3)) 1 = num (i+1) := by
      rw [d1.val,regs,load.other 1 (by decide),cx,num_inc]
    have go : cc (stage r (k+4)) 5 = decide (i+1 < n) := by
      rw [cc,f,cmpNe,nxt,d1.other 2 (by decide),regs,load.other 2 (by decide),dx,num_small (by omega),num_small (by omega),
        Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
      omega
    have d3 := Loop.branch (p := 0x206e7e) o d2.dest 0xf0 _ go (by constructor; decide; decide; kernel_rfl) (by decide)
    have st := d1.still.trans (d2.still.trans d3.still)
    refine ⟨k+5,?_,by rw [d3.regs,d2.regs,nxt],?_,((Flow.plain load.still).trans fl).trans (.plain st),?_⟩
    · have z := d3.dest; simp only [decide_eq_true_eq] at z; exact z
    · intro j n1 n7; rw [d3.regs,d2.regs,d1.other j n1,regs,load.other j n7]
    · refine (stillMemLoadEq st _ 8 (by omega)).trans ((memLoad_after_store_self after (by omega) (by decide) (by decide)).trans ?_)
      change (reg (stage r (k+1)) 7).setWidth 8 = memLoad (M r k) (b + num i) 8
      rw [load.val,BitVec.setWidth_setWidth (by decide),BitVec.setWidth_eq]

private theorem bytesLoop (o : Ordinary r) (h : Reached r k root (bytePC c))
    (args : ByteArgs (M r k) c a b n)
    (ax : reg (stage r k) 0 = a) (si : reg (stage r k) 6 = b)
    (cx : reg (stage r k) 1 = 0) (dx : reg (stage r k) 2 = num n) (le : i ≤ n) :
    ∃ l, Reached r l root (if i < n then bytePC c else bytePop c) ∧
      reg (stage r l) 1 = num i ∧
      (∀ j, j ≠ 1 → j ≠ 7 → reg (stage r l) j = reg (stage r k) j) ∧
      Flow r k l (RangeMask a n) ∧
      ∀ j < i, memLoad (M r l) (a + num j) 8 = byteValue (M r k) c b j := by
  induction i with
  | zero => exact ⟨k,by rw [ite_eq_left args.pos]; exact h,cx,fun _ _ _ => rfl,.refl,by intros; omega⟩
  | succ i ih =>
    obtain ⟨l,pc,x,regs,fl,out⟩ := ih (by omega)
    rw [ite_eq_left (by omega)] at pc
    obtain ⟨u,d,y,reg',fl',v⟩ := byteStep o pc (args.flow fl) (by omega)
      ((regs 0 (by decide) (by decide)).trans ax) ((regs 6 (by decide) (by decide)).trans si)
      x ((regs 2 (by decide) (by decide)).trans dx)
    have := args.target.hi
    have ad : (a + num i).toNat = a.toNat+i := small_add (by omega)
    refine ⟨u,d,y,fun j n1 n7 => (reg' j n1 n7).trans (regs j n1 n7),fl.trans (fl'.allow ?_),?_⟩
    · intro z hz; unfold RangeMask at *; omega
    intro j hj
    by_cases eq : j = i
    · subst j
      exact v.trans (args.read (sp := 0) (fl.allow fun _ => Or.inr) (by omega))
    have aj : (a + num j).toNat = a.toNat+j := small_add (by omega)
    refine (flowMemLoadEq fl' _ _ (by omega) ?_).trans (out j (by omega))
    intro t ht; unfold RangeMask; rw [small_add (by omega)]; omega

private theorem bytesStart (o : Ordinary r) (h : Reached r k root (byteFn c))
    (ptr : reg (stage r k) 4 = sp) (room : Cell (M r k) (sp-8))
    (nz : reg (stage r k) 2 ≠ 0) :
    Reached r (k+7) root (bytePC c) ∧ reg (stage r (k+7)) 4 = sp-8 ∧
    reg (stage r (k+7)) 0 = reg (stage r k) 7 ∧ reg (stage r (k+7)) 1 = 0 ∧
    (∀ j, j ≠ 0 → j ≠ 1 → j ≠ 4 → j ≠ 5 → reg (stage r (k+7)) j = reg (stage r k) j) ∧
    Flow r k (k+7) (StackPart sp) ∧ Contains (M r (k+7)) (sp-8) (reg (stage r k) 5) := by
  cases c
  · have p : Pushed r k root 0x206ef1 (sp-8) (reg (stage r k) 5) :=
      push o (p := 0x206ef0) h (by rw [ptr]) room 0x55 (by unfold PushOpcode; decide) b206ef0
    have t : Changed r (k+1) root 0x206ef4 5 (reg (stage r (k+1)) 4) :=
      mov64RRStep o p.dest 0x48 0xe5 (by decide) rfl b206ef1
    have a := Transfer.op6e64 o t.dest b206ef4
    obtain ⟨v,f⟩ := Transfer.testDx o a.dest b206ef7
    have off : cc (stage r (k+4)) 4 = false := by
      rw [f,a.other 2 (by decide),t.other 2 (by decide),p.regs 2 (by decide),decide_eq_false nz]
    have w := cond8 o v.dest 4 0x10 _ off b206efa (by decide)
    have e := Transfer.op6e6c o (p := 0x206efc) w.dest b206efc
    have z := Transfer.alignBytes o e.dest b206efe
    have st := (t.still.trans a.still).trans ((v.still.trans w.still).trans (e.still.trans z.still))
    refine ⟨z.dest,?_,?_,(z.regs 1).trans e.val,?_,(Flow.push p (sub8Bound room)).trans (.plain st),
      (Contains.move ⟨p.keep room,p.top⟩ st.frame)⟩
    · rw [z.regs,e.other 4 (by decide),w.regs,v.regs,a.other 4 (by decide),t.other 4 (by decide),p.ptr]
    · rw [z.regs,e.other 0 (by decide),w.regs,v.regs,a.val,t.other 7 (by decide),p.regs 7 (by decide)]
    · intro j n0 n1 n4 n5
      rw [z.regs,e.other j n1,w.regs,v.regs,a.other j n0,t.other j n5,p.regs j n4]
  · have p : Pushed r k root 0x206e61 (sp-8) (reg (stage r k) 5) :=
      push o (p := 0x206e60) h (by rw [ptr]) room 0x55 (by unfold PushOpcode; decide)
        (by constructor; decide; decide; kernel_rfl)
    obtain ⟨t,_,dest,cx⟩ := Direct.memcpyStart o p.dest (by rw [p.regs 2 (by decide)]; exact nz)
    refine ⟨t.dest,(t.kept 4 (by decide)).trans p.ptr,dest.trans (p.regs 7 (by decide)),cx,?_,
      (Flow.push p (sub8Bound room)).trans (.plain t.still),Contains.move ⟨p.keep room,p.top⟩ t.still.frame⟩
    intro j n0 n1 n4 n5
    exact (t.kept j (by simp; exact ⟨n0,n1,n5⟩)).trans (p.regs j n4)

theorem lowBytes (o : Ordinary r) (h : Reached r k root (byteFn c))
    (ptr : reg (stage r k) 4 = sp) (top : Contains (M r k) sp ret)
    (room : Cell (M r k) (sp-8)) (low : ret.toNat < 2^32)
    (args : ByteArgs (M r k) c a b n) (di : reg (stage r k) 7 = a)
    (si : reg (stage r k) 6 = b) (dx : reg (stage r k) 2 = num n) :
    ∃ l, OfilePutResult r k l root ret sp (ByteWrites sp a n) ∧
      ∀ j < n, memLoad (M r l) (a + num j) 8 = byteValue (M r k) c b j := by
  have nz : reg (stage r k) 2 ≠ 0 := by
    have := args.cap; have := args.pos
    rw [dx]; intro z
    have e := num_small (i := n) (by omega)
    rw [z] at e; change 0 = n at e; omega
  obtain ⟨d,stack,ax,cx,kept,fl,saved⟩ := bytesStart o h ptr room nz
  obtain ⟨l,done,_,regs,body,out⟩ := bytesLoop o d (args.flow fl) (ax.trans di)
    ((kept 6 (by decide) (by decide) (by decide) (by decide)).trans si) cx
    ((kept 2 (by decide) (by decide) (by decide) (by decide)).trans dx) (Nat.le_refl n)
  rw [ite_eq_right (Nat.lt_irrefl _)] at done
  have := args.target.hi
  have above : Pipes.Above (M r l) (M r (k+7)) (sp-8) := by
    intro x lo hi
    apply body.frame x (.inl hi)
    have := room.lo; unfold RangeMask; omega
  have q1 : Popped r l root (if c then 0x206e81 else 0x206f0d) (sp-8) 5 (reg (stage r k) 5) := by
    have s := (regs 4 (by decide) (by decide)).trans stack
    have v := saved.above (Nat.le_refl _) above
    cases c
    · exact pop o (p := 0x206f0c) done s v 0x5d (by unfold PopOpcode; decide) (by decide) b206f0c
    · exact pop o (p := 0x206e80) done s v 0x5d (by unfold PopOpcode; decide) (by decide)
        (by constructor; decide; decide; kernel_rfl)
  have q2 := leave o q1.dest (q1.ptr.trans (BitVec.sub_add_cancel sp 8))
    (((stackTop fl top).above (by have := sub8Bound room; omega) above).move q1.below) low
    (by cases c <;> (constructor; decide; decide; kernel_rfl))
  have st := q1.still.trans q2.still
  refine ⟨l+2,⟨q2.dest,q2.val,?_,(fl.join body).trans (.plain st)⟩,?_⟩
  · intro j hc n4
    by_cases eq : j = 5
    · subst j; exact (q2.other 5 (by decide)).trans q1.val
    have n0 : j ≠ 0 := by rintro rfl; exact (by decide : ¬callee 0) hc
    have n1 : j ≠ 1 := by rintro rfl; exact (by decide : ¬callee 1) hc
    have n7 : j ≠ 7 := by rintro rfl; exact (by decide : ¬callee 7) hc
    rw [q2.other j n4,q1.regs j eq n4,regs j n1 n7,kept j n0 n1 n4 eq]
  · intro j hj
    have aj : (a + num j).toNat = a.toNat+j := small_add (by omega)
    exact (stillMemLoadEq st _ 8 (by omega)).trans ((out j hj).trans
      (args.read (fl.allow fun _ => Or.inl) hj))

end Channel
end JobChannel.HTTPS.Agent.Low
