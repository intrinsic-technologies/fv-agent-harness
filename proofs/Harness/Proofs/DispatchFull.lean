import Harness.Proofs.DispatchRoutes
import Harness.Proofs.FdConfinement
import Harness.Proofs.ExchangeFrame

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
namespace Dispatch
open Channel
open Sched (M D R Slot)
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open Trap (mov64Imm32Step pushImm8Step)

variable {r : KernelRun} {k l u depth : Nat}
variable {root ret sp p q pc nr a b c v : Word} {slot : Slot}
variable {P : Word → Prop}

open AuthBytes

variable {tf : Word} {Q : Word → Prop}

structure DispatchInput (r : KernelRun) (k : Nat) (root ret tf : Word) (slot : Slot)
    (nr : Word) : Prop where
  entry : Entering r k root 0x200c70 ret 23
  arg : R r k 7 = tf
  mem : ProcMem (M r k)
  cur : ramReadU32 (M r k) curSlotAddr = slot.val.toUInt32
  src : TfBacked (M r k) tf
  dst : ProcTfWritable (M r k) slot
  disj : (R r k 4).toNat ≤ tf.toNat
  running : D r k (stateAddr slot) 32 = 1
  number : D r k (tf + num (8*14)) 64 = nr

structure Prepared (r : KernelRun) (k : Nat) (root ret tf : Word) (slot : Slot)
    (nr : Word) : Prop where
  call : Call r (k+135) root 0x200cae (Roles.procAddr slot) nr 15
  rsp : R r (k+135) 4 = R r k 4 - 48
  rbx : R r (k+135) 3 = tf
  r15 : R r (k+135) 15 = num (slot.val * 0x390)
  saved : Words (M r (k+135)) (R r k 4 - 40) (dispatchSaved r k ret)
  flow : Flow r k (k+135) (TfMask (R r k 4) slot)
  copied : ∀ i < 22, D r (k+135) (tfWord slot i) 64 = D r k (tf + num (8*i)) 64

structure Dispatched (r : KernelRun) (k l : Nat) (root ret tf : Word) (slot : Slot)
    (v : Word) (P : Word → Prop) : Prop where
  entry : Entering r l root 0x201f30 ret 21
  rdi : R r l 7 = tf
  rsp : R r l 4 = R r k 4
  value : D r l (tfWord slot 14) 64 = v
  running : D r l (stateAddr slot) 32 = 1
  other : ∀ i < 22, i ≠ 14 → D r l (tfWord slot i) 64 = D r k (tf + num (8*i)) 64
  flow : Flow r k l P

abbrev CleanDispatch (r : KernelRun) (k l : Nat) (root ret tf : Word) (slot : Slot) (v : Word) :=
  Dispatched r k l root ret tf slot v (DispatchMask (R r k 4) slot)

theorem tfOffset (s : Slot) (i : Nat) :
    Roles.procAddr s + num (0x200 + 8*i) = tfWord s i := by
  unfold tfWord tfBase num
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat]

theorem prepare (o : Ordinary r) (e : DispatchInput r k root ret tf slot nr) :
    Prepared r k root ret tf slot nr := by
  obtain ⟨ent, rsp, arg, rbx, _, r15, saved, fl, copy⟩ :=
    dispatchEnter (depth := 16) o e.entry e.arg ⟨e.mem.read (by decide) (by decide), e.cur⟩
      e.src e.dst e.disj
  refine ⟨⟨ent, arg, procPtr slot, e.mem.flow fl, ?_⟩, rsp, rbx, r15, saved, fl, copy⟩
  exact (congrArg (fun x => D r (k+135) x 64) (tfOffset slot 14)).trans
    ((copy 14 (by decide)).trans e.number)

theorem Prepared.read {n : Nat} (h : Prepared r k root ret tf slot nr)
    (hi : p.toNat + n / 8 ≤ 0x1200000)
    (off : p.toNat + n / 8 ≤ (tfBase slot).toNat ∨ (tfBase slot).toNat + 176 ≤ p.toNat) :
    D r (k+135) p n = D r k p n := by
  apply Channel.flowMemLoadEq h.flow p n (by omega)
  intro j hj mask
  have := Pipes.small_add (a := p) (i := j) (by omega)
  rcases mask with a|b
  · have := a.1; omega
  · unfold TfWrite at b; omega

theorem Prepared.field {off n : Nat} (h : Prepared r k root ret tf slot nr)
    (lo : 0x2b0 ≤ off) (hi : off + n / 8 ≤ 0x390) :
    D r (k+135) (Roles.procAddr slot + num off) n = D r k (Roles.procAddr slot + num off) n := by
  have := procAddr_val slot
  have := tfBase_val slot
  have := Pipes.small_add (a := Roles.procAddr slot) (i := off) (by omega)
  unfold num
  exact h.read (by omega) (.inr (by omega))

theorem fdAway (sp : Word) (s : Slot) (x : Word)
    (lo : (tfBase s).toNat ≤ x.toNat) (hi : x.toNat < (tfBase s).toNat + 180) :
    ¬ FdLifecycleMask sp s x := by
  have := tfBase_val s
  rintro (hs|hp|ho|hpi|hr)
  · have := hs.1; omega
  · have := procFdBytes_bounds s hp; omega
  · unfold AllOfileBytes at ho; omega
  · unfold AllPipeBytes at hpi; omega
  · unfold RamfsBytes at hr; omega

private theorem plusEight (sp : Word) : sp - 48 + 8 = sp - 40 := by
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  exact congrArg (sp + ·) (by decide)

private theorem minusEight (sp : Word) : sp - 40 - 8 = sp - 48 := by
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  exact congrArg (sp + ·) (by decide)

theorem finishDispatch (o : Ordinary r) (e : DispatchInput r k root ret tf slot nr)
    (h : Prepared r k root ret tf slot nr)
    (z : SyscallResult r (k+135) l root 0x200cae (R r (k+135) 4) v P) (normal : v ≠ kBlock)
    (bound : ∀ x, P x → FdLifecycleMask (R r (k+135) 4) slot x)
    (base : ∀ x, DispatchMask (R r k 4) slot x → Q x)
    (body : ∀ x, P x → Q x) :
    Dispatched r k (l+14) root ret tf slot v Q := by
  let sp := R r k 4
  have slo : 0x1200000 ≤ sp.toNat := e.entry.stack.words.first.lo
  have le : (sp - 48).toNat ≤ (sp - 40).toNat := by
    rw [BitVec.toNat_sub_of_le (by change 48 ≤ sp.toNat; omega),
      BitVec.toNat_sub_of_le (by change 40 ≤ sp.toNat; omega)]
    change sp.toNat - 48 ≤ sp.toNat - 40
    omega
  have f := z.flow.allow bound
  rw [h.rsp] at f
  have cells : Cell (M r (k+135)) (sp - 48) := by
    have c := h.call.entry.stack.words.first.toCell
    exact h.rsp ▸ (show Cell (M r (k+135)) (R r (k+135) 4) from c)
  have free : Space (M r (k+135)) (sp - 48) 17 := by
    rw [show sp - 48 = R r (k+135) 4 from h.rsp.symm]
    exact h.call.entry.stack.free
  have saved : Words (M r l) (sp - 40) (dispatchSaved r k ret) :=
    h.saved.above fun y lo hi => f.frame y (.inl hi)
      (fdLifecycleMask_offStackAbove _ slot (Nat.le_trans le lo) hi cells.lo)
  have room : Space (M r l) (sp - 40) 16 := by
    exact ⟨by rw [minusEight]; exact f.cell cells,
      by rw [minusEight]; exact Channel.flowSpace f (free.limit (by decide))⟩
  have tfb := tfBase_val slot
  have sb := stateAddr_val slot
  have eq (x : Word) (n : Nat) (lo : (tfBase slot).toNat ≤ x.toNat)
      (hi : x.toNat + n / 8 ≤ (tfBase slot).toNat + 180) :
      D r l x n = D r (k+135) x n := by
    apply Channel.flowMemLoadEq f x n (by omega)
    intro i bi
    have := Pipes.small_add (a := x) (i := i) (by omega)
    exact fdAway _ slot _ (by omega) (by omega)
  have run : D r l (stateAddr slot) 32 = 1 :=
    (eq _ 32 (by omega) (by omega)).trans ((h.read (by omega) (.inr (by omega))).trans e.running)
  have mem := h.call.mem.flow f
  have wr : Writable (M r l) (tfWord slot 14) 8 := by
    have := tfWord_val slot (i := 14) (by decide)
    exact ⟨mem.read (by omega) (by omega), (e.dst 14 (by decide)).safe⟩
  have rsp : R r l 4 = sp - 40 :=
    z.rsp.trans ((congrArg (· + 8) h.rsp).trans (plusEight sp))
  obtain ⟨ent, fl, arg, pos, _, _, _, _, val, state, other⟩ :=
    dispatchExitNormal o z.dest ((z.callee 15 (by decide) (by decide)).trans h.r15)
      ((z.callee 3 (by decide) (by decide)).trans h.rbx) rsp z.rax normal saved room e.entry.low
      ⟨mem.read (by omega) (by omega), run⟩ wr
  refine ⟨ent, arg, pos, val, state, ?_,
    ((h.flow.allow fun x hx => base x hx.toDispatch).trans (z.flow.allow body)).trans
      (fl.allow fun x hx => base x (.inr hx))⟩
  intro i hi ne
  have := tfWord_val slot hi
  exact (other i hi ne).trans ((eq _ 64 (by omega) (by omega)).trans (h.copied i hi))

theorem finishClean (o : Ordinary r) (e : DispatchInput r k root ret tf slot nr)
    (h : Prepared r k root ret tf slot nr)
    (z : SyscallResult r (k+135) l root 0x200cae (R r (k+135) 4) v P) (normal : v ≠ kBlock)
    (bound : ∀ x, P x → StackPart (R r (k+135) 4) x) :
    CleanDispatch r k (l+14) root ret tf slot v := by
  refine finishDispatch o e h z normal (fun x hx => .inl (bound x hx)) (fun _ hx => hx) ?_
  intro x hx
  obtain ⟨lo, hi⟩ := bound x hx
  have slo : 0x1200000 ≤ (R r k 4).toNat := e.entry.stack.words.first.lo
  rw [h.rsp, BitVec.toNat_sub_of_le (by change 48 ≤ (R r k 4).toNat; omega)] at hi
  exact .inl ⟨lo, by omega⟩

theorem dispatchNetDeny (o : Ordinary r) (e : DispatchInput r k root ret tf slot nr)
    (hn : ServiceNr nr) (no : NetDenied (M r k) (Roles.procAddr slot)) :
    ∃ l, CleanDispatch r k l root ret tf slot 0xffffffffffffffff := by
  have h := prepare o e
  have tfb := tfBase_val slot
  have cur := h.read (p := 0x20d1f0) (n := 32) (by decide)
    (.inl (by rw [tfb]; change 0x20d1f0 + 4 ≤ _; omega))
  have state := h.read (p := 0x20d4c0) (n := 32) (by decide)
    (by rw [tfb]; change 0x20d4c0 + 4 ≤ _ ∨ _ ≤ 0x20d4c0; omega)
  have cap := h.read (p := 0x20d4d0) (n := 32) (by decide)
    (by rw [tfb]; change 0x20d4d0 + 4 ≤ _ ∨ _ ≤ 0x20d4d0; omega)
  have bad : NetDenied (M r (k+135)) (Roles.procAddr slot) := by
    unfold NetDenied
    unfold D at cur state cap
    rw [cur, state, cap]; exact no
  obtain ⟨_, _, z⟩ := doSyscall_net_deny o h.call hn bad
  exact ⟨_, finishClean o e h z (by decide) (fun _ hx => hx.1)⟩

theorem dispatchApiTokenDenied (o : Ordinary r) (e : DispatchInput r k root ret tf slot 36)
    (notService : slot ≠ 0) :
    ∃ l, CleanDispatch r k l root ret tf slot 0xffffffffffffffff := by
  apply dispatchNetDeny o e (.inr (.inr rfl))
  left
  intro hp
  have addr := procAddr_val slot
  rw [hp] at addr
  change 0x20d210 = 0x20d210 + slot.val * 0x390 at addr
  exact notService (Fin.ext (by change slot.val = 0; omega))

/-- The service-only branch of service_input, before any access to the token. -/
structure ApiTokenEntry (r : KernelRun) (k l : Nat) (root tf : Word) : Prop where
  handler : Tail r (k+135) l root 0x200cae (Roles.procAddr 0) 0x200a3e 15 8
  dst : R r l 6 = D r k (tf + num (8*9)) 64
  flow : Flow r k l (DispatchMask (R r k 4) 0)

theorem dispatchApiToken (o : Ordinary r) (e : DispatchInput r k root ret tf 0 36)
    (ok : NetAllowed (M r k) (Roles.procAddr 0)) :
    ApiTokenEntry r k (k+170) root tf := by
  have h := prepare o e
  have cur := h.read (p := 0x20d1f0) (n := 32) (by decide) (by decide)
  have state := h.read (p := 0x20d4c0) (n := 32) (by decide) (by decide)
  have cap := h.read (p := 0x20d4d0) (n := 32) (by decide) (by decide)
  have allowed : NetAllowed (M r (k+135)) (Roles.procAddr 0) := by
    unfold NetAllowed
    unfold D at cur state cap
    rw [cur, state, cap]; exact ok
  have t := doSyscall_service_input o h.call (.inr rfl) allowed
  have dst : D r (k+135) (Roles.procAddr 0 + num (0x200 + 8*9)) 64 =
      D r k (tf + num (8*9)) 64 := by
    rw [tfOffset]; exact h.copied 9 (by decide)
  refine ⟨t, t.args.first.trans dst, (h.flow.allow fun _ x => x.toDispatch).trans (t.flow.allow ?_)⟩
  intro x hx
  obtain ⟨lo, hi⟩ := hx.1
  have slo : 0x1200000 ≤ (R r k 4).toNat := e.entry.stack.words.first.lo
  rw [h.rsp, BitVec.toNat_sub_of_le (by change 48 ≤ (R r k 4).toNat; omega)] at hi
  exact .inl ⟨lo, by omega⟩

theorem dispatchFsDeny (o : Ordinary r) (e : DispatchInput r k root ret tf slot nr)
    (hn : FsNr nr) (no : D r k (Roles.procAddr slot + 0x2c4) 32 = 0) :
    ∃ l, CleanDispatch r k l root ret tf slot 0xfffffffffffffff3 := by
  have h := prepare o e
  obtain ⟨_, _, z⟩ := doSyscall_fs_deny (depth := 11) o h.call hn
    ((h.field (off := 0x2c4) (n := 32) (by decide) (by decide)).trans no)
  exact ⟨_, finishClean o e h z (by decide) (fun _ hx => hx)⟩

theorem dispatchForkDeny (o : Ordinary r) (e : DispatchInput r k root ret tf slot 22)
    (no : D r k (Roles.procAddr slot + 0x2c8) 32 = 0) :
    CleanDispatch r k (k+174) root ret tf slot 0xffffffffffffffff := by
  have h := prepare o e
  have z := doSyscall_fork_deny o h.call
    ((h.field (off := 0x2c8) (n := 32) (by decide) (by decide)).trans no)
  exact finishClean o e h z (by decide) (fun _ hx => hx.1)

theorem dispatchEnosys (o : Ordinary r) (e : DispatchInput r k root ret tf slot nr)
    (bad : 37 ≤ nr.toNat) :
    CleanDispatch r k (k+157) root ret tf slot 0xffffffffffffffda := by
  have h := prepare o e
  exact finishClean o e h (doSyscall_enosys o h.call bad) (by decide) (fun _ hx => hx.1)

theorem doSyscall_getpid (o : Ordinary r) (e : Call r k root ret p 31 depth) :
    SyscallResult r k (k+26) root ret (R r k 4) ((D r k (p+0x2b4) 32).setWidth 64)
      (SavedBytes (R r k 4) 8) := by
  have t := route_getpid o e
  have s := sys_getpid o t.entry t.args.proc e.ptr (e.mem.flow t.flow)
  rw [num_word_eq_memLoad32] at s
  have eq := t.readFlag (off := 0x2b4) e.ptr (by decide)
  unfold D at eq
  change memLoad _ (p+0x2b4) 32 = memLoad _ (p+0x2b4) 32 at eq
  rw [eq] at s
  exact t.compose s (fun _ h => h) (fun _ h => t.rsp ▸ h)

theorem dispatchGetpid (o : Ordinary r) (e : DispatchInput r k root ret tf slot 31) :
    CleanDispatch r k (k+175) root ret tf slot ((D r k (Roles.procAddr slot + 0x2b4) 32).setWidth 64) := by
  have h := prepare o e
  have z := doSyscall_getpid o h.call
  have eq := h.field (off := 0x2b4) (n := 32) (by decide) (by decide)
  change D _ _ (Roles.procAddr slot + 0x2b4) 32 = D _ _ (Roles.procAddr slot + 0x2b4) 32 at eq
  rw [eq] at z
  refine finishClean o e h z ?_ (fun _ hx => hx.1)
  intro hit
  have b := congrArg BitVec.toNat hit
  rw [BitVec.toNat_setWidth] at b
  change _ = 0x4000000000000000 at b
  omega

def argAt (m : Ram) (tf : Word) (i : Nat) := memLoad m (tf + num (8*i)) 64

abbrev FdDispatch (r : KernelRun) (k l : Nat) (root ret tf : Word) (s : Slot) (v : Word) :=
  Dispatched r k l root ret tf s v
    (fun x => DispatchMask (R r k 4) s x ∨ FdLifecycleMask (R r (k+135) 4) s x)

abbrev FdTail (r : KernelRun) (k : Nat) (root : Word) (slot : Slot) (pc : Word) :=
  Tail r (k+135) (k+156) root 0x200cae (Roles.procAddr slot) pc 15 8

structure FdImage (r : KernelRun) (k : Nat) (tf : Word) (slot : Slot) : Prop where
  live : LiveTables (M r (k+156))
  first : R r (k+156) 6 = argAt (M r k) tf 9
  second : R r (k+156) 2 = argAt (M r k) tf 10
  third : R r (k+156) 1 = argAt (M r k) tf 11
  fds : ∀ f, fdOfile (M r (k+156)) slot f = fdOfile (M r k) slot f
  flags : ∀ f, fdFlags (M r (k+156)) slot f = fdFlags (M r k) slot f
  refs : ∀ i, ofileRefs (M r (k+156)) i = ofileRefs (M r k) i
  kinds : ∀ i, ofileKind (M r (k+156)) i = ofileKind (M r k) i
  idx : ∀ i, ofileIdx (M r (k+156)) i = ofileIdx (M r k) i

theorem fdImage (h : Prepared r k root ret tf slot nr) (t : FdTail r k root slot pc)
    (live : LiveTables (M r k)) : FdImage r k tf slot := by
  have f : Flow r (k+135) (k+156) (StackPart (R r (k+135) 4)) := t.flow.allow fun _ x => x.1
  have off (x : Word) (bits : Nat) (lo : (tfBase slot).toNat + 176 ≤ x.toNat)
      (hi : x.toNat + bits / 8 ≤ 0x1200000) : D r (k+156) x bits = D r k x bits :=
    (stackRead f hi).trans (h.read hi (.inr lo))
  have fb := tfBase_val slot
  have obj (i : Fin 128) (j : Nat) (hj : j ≤ 8) :
      D r (k+156) (ofileAddr i + num j) 32 = D r k (ofileAddr i + num j) 32 := by
    have := ofileAddr_bounds i
    have := Pipes.small_add (a := ofileAddr i) (i := j) (by omega)
    unfold num
    exact off _ _ (by omega) (by omega)
  have arg (i : Nat) (hi : i < 22) :
      D r (k+135) (Roles.procAddr slot + num (0x200 + 8*i)) 64 = argAt (M r k) tf i := by
    rw [tfOffset]; exact h.copied i hi
  refine ⟨(live.flow h.flow).flow f, t.args.first.trans (arg 9 (by decide)),
    t.args.second.trans (arg 10 (by decide)), t.args.third.trans (arg 11 (by decide)),
    ?_, ?_, ?_, fun i => obj i 4 (by decide), fun i => obj i 8 (by decide)⟩
  · intro j
    have := fdAddr_val slot j
    exact congrArg BitVec.toNat (off (fdAddr slot j) 16 (by omega) (by omega))
  · intro j
    have := fdAddr_val slot j
    have := fdFlagsAddr_val slot j
    exact off (fdFlagsAddr slot j) 8 (by omega) (by omega)
  · intro i
    have := ofileAddr_bounds i
    exact off (ofileAddr i) 32 (by omega) (by omega)

theorem FdImage.pipes (h : FdImage r k tf slot) (pv : PipeIdxValid (M r k)) :
    PipeIdxValid (M r (k+156)) := by
  intro i
  rw [h.refs, h.kinds, h.idx]
  exact pv i

theorem finishFd (o : Ordinary r) (e : DispatchInput r k root ret tf slot nr)
    (h : Prepared r k root ret tf slot nr) (t : FdTail r k root slot pc)
    (s : SyscallResult r (k+156) l root 0x200cae (R r (k+156) 4) v P)
    (normal : v ≠ kBlock) (sub : ∀ x, P x → FdLifecycleMask (R r (k+156) 4) slot x) :
    FdDispatch r k (l+14) root ret tf slot v := by
  have z := t.compose (Q := FdLifecycleMask (R r (k+135) 4) slot) s (fun _ x => .inl x.1)
    (fun x hx => by rw [←t.rsp]; exact sub x hx)
  exact finishDispatch o e h z normal (fun _ hx => hx) (fun _ hx => .inl hx) (fun _ hx => .inr hx)

theorem fdNormal (f : Fin 32) : num f.val ≠ kBlock := by
  intro eq
  have := congrArg BitVec.toNat eq
  unfold num at this
  rw [BitVec.toNat_ofNat] at this
  change _ = 0x4000000000000000 at this
  omega

def BadFd (m : Ram) (s : Slot) (a : Word) : Prop :=
  31 < a.toNat ∨ ∃ f : Fin 32, a = num f.val ∧ (fdOfile m s f = 0 ∨ 128 < fdOfile m s f)

theorem FdImage.bad (h : FdImage r k tf slot) (bad : BadFd (M r k) slot (argAt (M r k) tf 9)) :
    BadFd (M r (k+156)) slot (R r (k+156) 6) := by
  rw [h.first]
  unfold BadFd
  simp only [h.fds]
  exact bad

inductive CloseCase (r : KernelRun) (k : Nat) (root tf : Word) (s : Slot) : Word → Prop
  | bad (invalid : BadFd (M r k) s (argAt (M r k) tf 9)) : CloseCase r k root tf s 0xfffffffffffffff7
  | close (f : Fin 32) (i : Fin 128) (fd : argAt (M r k) tf 9 = num f.val)
      (idx : fdOfile (M r k) s f = i.val+1) (pv : PipeIdxValid (M r k))
      (files : OfilePutNonPipe r root 15) : CloseCase r k root tf s 0

theorem dispatchClose (o : Ordinary r) (e : DispatchInput r k root ret tf slot 5)
    (live : LiveTables (M r k)) (req : CloseCase r k root tf slot v) :
    ∃ l, FdDispatch r k l root ret tf slot v := by
  have h := prepare o e
  have t : FdTail r k root slot 0x202ac0 := route_close o h.call
  have m := fdImage h t live
  cases req with
  | bad b =>
    obtain ⟨_, s⟩ := sys_close_ebadf o t.entry.dest rfl t.entry.stack.words.first t.entry.low
      m.live t.args.proc (m.bad b)
    exact ⟨_, finishFd o e h t s (by decide) (fun _ x => x.elim)⟩
  | close f i fd idx pv files =>
    obtain ⟨_, s, _⟩ := sys_close_any (depth := 15) (idx := i) (fd := f) (by decide) o t.entry.dest
      rfl t.entry.stack.words.first t.entry.stack.free t.entry.low m.live t.args.proc
      (m.first.trans fd) ((m.fds f).trans idx) (m.pipes pv) files
    exact ⟨_, finishFd o e h t s (by decide) (fun _ x => x)⟩

inductive DupCase (r : KernelRun) (k : Nat) (root tf : Word) (s : Slot) : Word → Prop
  | bad (invalid : BadFd (M r k) s (argAt (M r k) tf 9) ∨ 31 < (argAt (M r k) tf 10).toNat) :
      DupCase r k root tf s 0xfffffffffffffff7
  | same (f : Fin 32) (fd : argAt (M r k) tf 9 = num f.val) (new : argAt (M r k) tf 10 = num f.val)
      (ok : 1 ≤ fdOfile (M r k) s f ∧ fdOfile (M r k) s f ≤ 128) :
      DupCase r k root tf s (num f.val)
  | copy (f g : Fin 32) (i : Fin 128) (ne : f ≠ g) (fd : argAt (M r k) tf 9 = num f.val)
      (new : argAt (M r k) tf 10 = num g.val) (idx : fdOfile (M r k) s f = i.val+1)
      (valid : FdValidTable (M r k) s)
      (opened : ofileRefs (M r k) i ≠ 0 ∨ (ofileKind (M r k) i ≠ 3 ∧ ofileKind (M r k) i ≠ 4))
      (pv : PipeIdxValid (M r k)) (files : OfilePutNonPipe r root 11) :
      DupCase r k root tf s (num g.val)

theorem dispatchDup2 (o : Ordinary r) (e : DispatchInput r k root ret tf slot 28)
    (live : LiveTables (M r k)) (req : DupCase r k root tf slot v) :
    ∃ l, FdDispatch r k l root ret tf slot v := by
  have h := prepare o e
  have t : FdTail r k root slot 0x202df0 := route_dup2 o h.call
  have m := fdImage h t live
  cases req with
  | bad b =>
    obtain ⟨_, s⟩ := sys_dup2_ebadf o t.entry.dest rfl t.entry.stack.words.first t.entry.low
      m.live t.args.proc (by
        rcases b with old|new
        · rcases m.bad old with gt|⟨f, eq, bad⟩
          · exact .inl gt
          · exact .inr ⟨f, eq, .inl bad⟩
        · by_cases gt : 31 < (R r (k+156) 6).toNat
          · exact .inl gt
          · exact .inr ⟨⟨_, Nat.lt_succ_of_le (Nat.le_of_not_gt gt)⟩,
              (by unfold num; simp), .inr (by rw [←m.second] at new; exact new)⟩)
    exact ⟨_, finishFd o e h t s (by decide) (fun _ x => x.elim)⟩
  | same f fd new ok =>
    have s := sys_dup2_same (fd := f) o t.entry.dest rfl t.entry.stack.words.first t.entry.low
      m.live t.args.proc (m.first.trans fd) (m.second.trans new) (by rw [m.fds]; exact ok)
    exact ⟨_, finishFd o e h t s (fdNormal f) (fun _ x => x.elim)⟩
  | copy f g i ne fd new idx valid opened pv files =>
    obtain ⟨_, s, _⟩ := sys_dup2_diff (depth := 11) (oldIdx := i) (by decide) o t.entry.dest
      rfl t.entry.stack.words.first t.entry.stack.free t.entry.low m.live ne t.args.proc
      (m.first.trans fd) (m.second.trans new) ((m.fds f).trans idx)
      (fun j => by rw [m.fds]; exact valid j) (by rw [m.refs, m.kinds]; exact opened)
      (m.pipes pv) files
    exact ⟨_, finishFd o e h t s (fdNormal g) (fun _ x => x)⟩

def DupCmd (cmd : Word) : Prop := cmd = 0 ∨ cmd = 0x406

inductive FcntlOp (m : Ram) (s : Slot) (f : Fin 32) (cmd param : Word) : Word → Prop
  | invalid (other : cmd ≠ 0 ∧ cmd ≠ 1 ∧ cmd ≠ 2 ∧ cmd ≠ 0x406) :
      FcntlOp m s f cmd param 0xffffffffffffffea
  | get (h : cmd = 1) :
      FcntlOp m s f cmd param (if (fdFlags m s f &&& 3#8) ≠ 0 then 1 else 0)
  | set (h : cmd = 2) : FcntlOp m s f cmd param 0
  | high (h : DupCmd cmd) (gt : 31 < param.toNat) : FcntlOp m s f cmd param 0xffffffffffffffea
  | full (h : DupCmd cmd) (start : Fin 32) (lo : param = num start.val)
      (used : ∀ j : Fin 32, start.val ≤ j.val → fdOfile m s j ≠ 0) :
      FcntlOp m s f cmd param 0xffffffffffffffe8
  | dup (h : DupCmd cmd) (start dst : Fin 32) (lo : param = num start.val)
      (ge : start.val ≤ dst.val) (free : fdOfile m s dst = 0)
      (first : ∀ j : Fin 32, start.val ≤ j.val → j.val < dst.val → fdOfile m s j ≠ 0) :
      FcntlOp m s f cmd param (num dst.val)

def FcntlCase (m : Ram) (tf : Word) (s : Slot) (v : Word) : Prop :=
  (BadFd m s (argAt m tf 9) ∧ v = 0xfffffffffffffff7) ∨
  ∃ (f : Fin 32) (i : Fin 128), argAt m tf 9 = num f.val ∧ fdOfile m s f = i.val+1 ∧
    FcntlOp m s f (argAt m tf 10) (argAt m tf 11) v

theorem dispatchFcntl (o : Ordinary r) (e : DispatchInput r k root ret tf slot 29)
    (live : LiveTables (M r k)) (req : FcntlCase (M r k) tf slot v) :
    ∃ l, FdDispatch r k l root ret tf slot v := by
  have h := prepare o e
  have t : FdTail r k root slot 0x202ec0 := route_fcntl o h.call
  have m := fdImage h t live
  have top := t.entry.stack.words.first
  rcases req with ⟨bad, rfl⟩|⟨f, i, fd, idx, op⟩
  · obtain ⟨_, s⟩ := sys_fcntl_ebadf o t.entry.dest rfl top t.entry.low m.live t.args.proc (m.bad bad)
    exact ⟨_, finishFd o e h t s (by decide) (fun _ x => x.elim)⟩
  have arg := m.first.trans fd
  have ofile := (m.fds f).trans idx
  have ok : 1 ≤ fdOfile (M r (k+156)) slot f ∧ fdOfile (M r (k+156)) slot f ≤ 128 := by
    rw [ofile]; omega
  have dup (d : DupCmd (argAt (M r k) tf 10)) :
      R r (k+156) 2 = 0 ∨ R r (k+156) 2 = 0x406 := by rw [m.second]; exact d
  cases op with
  | invalid other =>
    obtain ⟨_, s⟩ := sys_fcntl_einval (fd := f) o t.entry.dest rfl top t.entry.low m.live
      t.args.proc arg ok (by rw [←m.second] at other; exact other)
    exact ⟨_, finishFd o e h t s (by decide) (fun _ x => x.elim)⟩
  | get cmd =>
    have s := sys_fcntl_getfd (fd := f) o t.entry.dest rfl top t.entry.low m.live t.args.proc
      arg (m.second.trans cmd) ok
    have flags := m.flags f
    unfold M at flags
    rw [flags] at s
    exact ⟨_, finishFd o e h t s (by split <;> decide) (fun _ x => x.elim)⟩
  | set cmd =>
    have s := (sys_fcntl_setfd (fd := f) o t.entry.dest rfl top t.entry.low m.live t.args.proc
      arg (m.second.trans cmd) ok).1
    exact ⟨_, finishFd o e h t s (by decide) (fun _ x => .inr (.inl (fdSlotBytes_toProcFd slot f x)))⟩
  | high cmd gt =>
    obtain ⟨_, s⟩ := sys_fcntl_dupfd_einval (fd := f) o t.entry.dest rfl top t.entry.low m.live
      t.args.proc arg ok (dup cmd) (by rw [←m.third] at gt; exact gt)
    exact ⟨_, finishFd o e h t s (by decide) (fun _ x => x.elim)⟩
  | full cmd start lo used =>
    obtain ⟨_, s⟩ := sys_fcntl_dupfd_emfile (fd := f) (minfd := start) o t.entry.dest rfl top
      t.entry.low m.live t.args.proc arg ok (dup cmd) (m.third.trans lo)
      (fun j ge => by rw [m.fds]; exact used j ge)
    exact ⟨_, finishFd o e h t s (by decide) (fun _ x => x.elim)⟩
  | dup cmd start dst lo ge free first =>
    obtain ⟨_, d, gd, empty, prev, s, _⟩ :=
      sys_fcntl_dupfd_ok (fd := f) (minfd := start) (oldIdx := i) o t.entry.dest rfl top
        (t.entry.stack.free.limit (by decide)) t.entry.low m.live t.args.proc arg ofile (dup cmd)
        (m.third.trans lo) ⟨dst, ge, (m.fds dst).trans free⟩
    have same : d = dst := by
      apply Fin.ext
      by_cases lt : d.val < dst.val
      · exact False.elim (first d gd lt ((m.fds d).symm.trans empty))
      by_cases gt : dst.val < d.val
      · exact False.elim (prev dst ge gt ((m.fds dst).trans free))
      omega
    subst d
    refine ⟨_, finishFd o e h t s (fdNormal dst) ?_⟩
    rintro x (st|file|obj)
    · exact .inl st
    · exact .inr (.inl (fdSlotBytes_toProcFd slot dst file))
    · exact .inr (.inr (.inl (ofileBytes_toAll i obj)))

open Sched Trap Exchange
variable {old : Option Slot}

structure DenyEntry (r : KernelRun) (k : Nat) (s : Slot) (old : Option Slot) (nr : Word) : Prop where
  reached : Reached r k (c6iMetalLayout.slotPml4 s) 0x207070
  bank : Bank r k
  userRsp : Writable (M r k) userRspAddr 8
  sysret : SysretHW (stage r k)
  roots : Roots r k (some s)
  owner : D r k 0x20d1f8 32 = key old
  run : D r k (field s 688) 32 = 1
  others : ∀ t : Slot, t ≠ s → D r k (field t 688) 32 ≠ 1 ∧ D r k (field t 688) 32 ≠ 2
  mode : D r k (field s 716) 32 = 0
  canonical : (R r k 1).toNat < 2^47
  number : R r k 0 = nr

def RoundWrites (y : Nat) : Prop := privateData y ∨ (0x62a980 ≤ y ∧ y < 0x62a988)

theorem roundBound {y : Nat} (h : RoundWrites y) :
    (0x1200000 ≤ y ∧ y < 0x1600000) ∨ (0x20d1f0 ≤ y ∧ y < 0x210b10) ∨
      (0x62a980 ≤ y ∧ y < 0x62a988) := by
  rcases h with a|b
  · have := privateBounds a; omega
  · exact .inr (.inr b)

structure DenyResult (r : KernelRun) (k l : Nat) (s : Slot) (v : Word) : Prop where
  later : k < l
  covered : r.Covered l
  quiet : ∀ j, k ≤ j → j < l → NoIssue r j
  cpl3 : (stage r l).CPL = 3
  cr3 : (stage r l).CR3 = c6iMetalLayout.slotPml4 s
  rip : (stage r l).RIP = R r k 1
  rsp : R r l 4 = R r k 4
  rax : R r l 0 = v
  saved : ∀ j : BitVec 5, j.toNat < 16 → j ≠ 0 → j ≠ 11 → R r l j = R r k j
  high : High (M r l) (M r k)
  frame : ∀ x : Word, Protected x → ¬ RoundWrites x.toNat → (M r l)[x]? = (M r k)[x]?
  pipes : ∀ j, k ≤ j → j < l → ∀ x, AllPipeBytes x → (M r (j+1))[x]? = (M r j)[x]?
  stationary : ∀ j, k ≤ j → j < l → ∀ d, Pipes.Stationary r j d

structure Entered (r : KernelRun) (k : Nat) (s : Slot) (nr : Word) : Prop where
  input : DispatchInput r (k+27) (c6iMetalLayout.slotPml4 s) 0x2070b2 kstackTf s nr
  rsp : R r (k+27) 4 = 0x123ff48
  flow : Flow r k (k+27) TrapEntryMask
  image : ∀ i, (hi : i < 22) → D r (k+27) (kstackTf + num (8*i)) 64 =
    (entryTf r k)[i]'(by simp [entryTf]; exact hi)

theorem readTrap {n : Nat} (f : Flow r k l TrapEntryMask)
    (hi : p.toNat + n / 8 ≤ 0x62a980) : D r l p n = D r k p n :=
  Channel.flowMemLoadEq f p n (by omega) (fun i bi mask => by
    have := Pipes.small_add (a := p) (i := i) (by omega)
    exact TrapEntryMask.offLow mask (by omega))

theorem enterDeny (o : Ordinary r) (e : DenyEntry r k slot old nr) :
    Entered r k slot nr := by
  obtain ⟨ent, fl, arg, rsp, ws, _⟩ :=
    syscallEntry o e.reached e.userRsp (bankStackBacked e.bank)
  have bank := bankFlow e.bank fl (fun _ hx hm => TrapEntryMask.offRemote hm (.inl hx))
  have image (i : Nat) (hi : i < 22) : D r (k+27) (kstackTf + num (8*i)) 64 =
      (entryTf r k)[i]'(by simp [entryTf]; exact hi) :=
    (wordsGet ws (by simp [entryTf]; decide)
      (show i < (entryTf r k).length by simp [entryTf]; exact hi)).value
  refine ⟨⟨ent, arg, (fun x lo hi => bank.live x (.inl ⟨lo, hi⟩)),
    curSlot_of_key slot ((readTrap fl (by decide)).trans e.roots.current),
    bankTfBacked bank, bankProcTfWritable bank slot, ?_, ?_, (image 14 (by decide)).trans e.number⟩,
    rsp, fl, image⟩
  · unfold R; rw [rsp]; decide
  · rw [stateAddr_eq_field]
    exact (readTrap fl (by rw [fieldNat _ (by decide)]; omega)).trans e.run

theorem sameSlotPlan (s : Slot) (run : D r k (field s 688) 32 = 1)
    (others : ∀ t : Slot, t ≠ s → D r k (field t 688) 32 ≠ 1 ∧ D r k (field t 688) 32 ≠ 2) :
    Plan r k (some s) 15 s none := by
  have hit : ∀ a : Slot, candidate (some a) 15 = a := by decide +kernel
  have miss : ∀ a j : Slot, j.val < 15 → candidate (some a) j.val ≠ a := by decide +kernel
  refine ⟨by decide, hit s, ?_, run⟩
  intro j hj
  have h := others _ (miss s ⟨j, by omega⟩ hj)
  exact ⟨h.1, fun b => absurd b h.2⟩

def BeforeLoad (s : Slot) (x : Word) := TrapEntryMask x ∨ DispatchMask 0x123ff48 s x

theorem beforePrivate {x : Word} (h : BeforeLoad slot x) : RoundWrites x.toNat := by
  rcases h with (st|cell)|(st|tfm)
  · have top : kstackTop.toNat = 0x1240000 := rfl
    exact .inl (.inl ⟨st.1, by have := st.2; omega⟩)
  · exact .inr cell
  · have top : (0x123ff48 : Word).toNat = 0x123ff48 := rfl
    exact .inl (.inl ⟨st.1, by have := st.2; omega⟩)
  · refine .inl (.inr (.inr ⟨slot, ?_⟩))
    unfold area
    rw [procNat]
    have := tfBase_val slot
    unfold ProcWrite at tfm
    omega

theorem loadDenied (o : Ordinary r) (hw : Hardware r)
    (e : DenyEntry r k slot old nr) (a0 : Entered r k slot nr)
    (z : CleanDispatch r (k+27) l (c6iMetalLayout.slotPml4 slot) 0x2070b2 kstackTf slot v) :
    ∃ u, Reached r u (c6iMetalLayout.slotPml4 slot) 0x2070b7 ∧ Bank r u ∧
      R r u 4 = kstackTf ∧ R r u 0 = 0 ∧ Trail r k u RoundWrites ∧
      ∀ j, (hj : j < 22) → D r u (kstackTf + num (8*j)) 64 =
        if j = 14 then v else (entryTf r k)[j]'(by simp [entryTf]; exact hj) := by
  have fl := z.flow
  rw [a0.rsp] at fl
  have f : Flow r k l (BeforeLoad slot) := a0.flow.join fl
  have bank := bankFlow e.bank f (fun _ ht hit => by
    have := tableBytes_bounds ht
    have := roundBound (beforePrivate hit)
    omega)
  have same (x : Word) (n : Nat) (hi : x.toNat + n / 8 ≤ 0x210b10)
      (sep : x.toNat + n / 8 ≤ (tfBase slot).toNat ∨ (tfBase slot).toNat + 180 ≤ x.toNat) :
      D r l x n = D r k x n := by
    apply Channel.flowMemLoadEq f x n (by omega)
    intro i bi
    have := Pipes.small_add (a := x) (i := i) (by omega)
    rintro (ht | hs | hp)
    · exact TrapEntryMask.offLow ht (by omega)
    · have := hs.1; omega
    · unfold ProcWrite at hp; omega
  have fb := tfBase_val slot
  have roots : Roots r l (some slot) := by
    refine ⟨(same 0x20d1f0 32 (by decide) (.inl (by change 0x20d1f0 + 4 ≤ _; omega))).trans
      e.roots.current, ?_, ?_⟩
    · exact (same (field slot 728) 64 (by rw [fieldNat _ (by decide)]; omega)
        (.inr (by rw [fieldNat _ (by decide)]; omega))).trans e.roots.prev
    · exact (same (field 0 728) 64 (by decide)
        (by rw [fieldNat _ (by decide)]; by_cases h : slot.val = 0 <;> omega)).trans e.roots.service
  have owner : D r l 0x20d1f8 32 = key old :=
    (same 0x20d1f8 32 (by decide) (.inl (by change 0x20d1f8 + 4 ≤ _; omega))).trans e.owner
  have mode : D r l (field slot 716) 32 = 0 :=
    (same _ 32 (by rw [fieldNat _ (by decide)]; omega)
      (.inr (by rw [fieldNat _ (by decide)]; omega))).trans e.mode
  have run : D r l (field slot 688) 32 = 1 := by
    rw [←stateAddr_eq_field]; exact z.running
  have others (s : Slot) (ne : s ≠ slot) :
      D r l (field s 688) 32 ≠ 1 ∧ D r l (field s 688) 32 ≠ 2 := by
    have neq : s.val ≠ slot.val := fun eq => ne (Fin.ext eq)
    have := fieldNat s (show 688 ≤ 912 by decide)
    rw [same _ 32 (by omega) (by omega)]
    exact e.others s ne
  have rsp := z.rsp.trans a0.rsp
  have top : Contains (M r l) 0x123ff48 0x2070b2 := by
    rw [←rsp]; exact z.entry.stack.words.first
  have here : Here r l (rootOf (some slot)) 0x201f30 := ⟨z.entry.dest, bank⟩
  obtain ⟨m, load⟩ := scheduleAndLoad o hw here rsp room_kstack top (by decide) z.rdi
    dest_kstack roots owner roots.prev (sameSlotPlan slot run others)
  have jmp := syscallReturnJmp o load.atEnd.dest
  have trail : Trail r l m RoundWrites := load.trail.widen fun y hy => by
    rcases possibleSchedule (room_kstack.weaken (by decide)) dest_kstack hy with h|⟨bad,_⟩
    · exact .inl h
    · cases bad
  have jumpFlow : Flow r m (m+1) NoMask := .plain jmp.still
  refine ⟨m+1, jmp.dest, load.atEnd.bank.same jmp.below jmp.high.ram,
    (jmp.regs 4).trans (load.ptr.trans (by decide)), ?_,
    ((flowToTrail f (fun _ hx => beforePrivate hx)).trans trail).trans
      (flowToTrail jumpFlow (fun _ hx => False.elim hx)), ?_⟩
  · exact (jmp.regs 0).trans (load.mode.trans (by rw [mode]; rfl))
  · intro j hj
    have pos : (kstackTf + num (8*j)).toNat = 0x123ff50 + 8*j := by
      have base : kstackTf.toNat = 0x123ff50 := rfl
      unfold num; rw [Pipes.small_add (by omega), base]
    have eq : D r m (kstackTf + num (8*j)) 64 = D r l (row slot j) 64 := by
      simpa [plus, num] using load.entryImage j hj
    have keep : D r (m+1) (kstackTf + num (8*j)) 64 = D r m (kstackTf + num (8*j)) 64 :=
      Channel.flowMemLoadEq jumpFlow _ _ (by omega) (fun _ _ => id)
    rw [keep, eq, ←tfWord_eq_row slot hj]
    by_cases h14 : j = 14
    · subst j; rw [ite_eq_left rfl]; exact z.value
    · rw [ite_eq_right h14]; exact (z.other j hj h14).trans (a0.image j hj)

theorem resumeDenied (o : Ordinary r) (hw : Hardware r)
    (e : DenyEntry r k slot old nr) (a0 : Entered r k slot nr)
    (z : CleanDispatch r (k+27) l (c6iMetalLayout.slotPml4 slot) 0x2070b2 kstackTf slot v) :
    ∃ stop, DenyResult r k stop slot v := by
  obtain ⟨m, dest, bank, rsp, mode, tr, image⟩ := loadDenied o hw e a0 z
  have frame (i : Nat) (hi : i < 22) : memLoad (M r m) (kstackTf + num (8*i)) 64 =
      if i = 14 then v else (entryTf r k)[i]'(by simp [entryTf]; exact hi) := image i hi
  obtain ⟨land, rip, r4, r0, r3, r1, r2, r6, r7, r5, r8, r9, r10, _, r12, r13, r14, r15, _, _⟩ :=
    trapExitSysretq o dest rsp mode (bankStackBacked bank) (sysretHWOfKept e.sysret tr.ctrl)
      (by exact frame 18 (by decide)) (by exact frame 21 (by decide))
      (by rw [show memLoad (r.state m).cpu.external (kstackTf + num (8*17)) 64 = R r k 1
        from frame 17 (by decide)]; exact e.canonical)
  have pipe (j : Nat) (lo : k ≤ j) (hi : j < m+31) (x : Word) (hx : AllPipeBytes x) :
      (M r (j+1))[x]? = (M r j)[x]? := by
    unfold AllPipeBytes at hx
    by_cases lt : j < m
    · exact tr.tick j lo lt x (by omega) (fun h => by have := roundBound h; omega)
    · exact land.tick j (by omega) hi x (by omega) id
  have keep : High (M r m) (M r k) := tr.high fun _ hit => by have := roundBound hit; omega
  have le := tr.order
  refine ⟨m+31, by omega, land.covered, ?_, land.cpl3, land.cr3, rip.trans (frame 17 (by decide)),
    r4.trans (frame 20 (by decide)), r0.trans (frame 14 (by decide)), ?_,
    fun x hx => (land.frame x (.inr hx) id).trans (keep x hx),
    fun x hx off => (land.frame x hx id).trans (tr.frame x hx off),
    pipe, fun j lo hi => stationaryOfPipeEq (fun x a b => pipe j lo hi x ⟨a,b⟩)⟩
  · intro j lo hi
    by_cases lt : j < m
    · exact tr.quiet j lo lt
    · exact land.quiet j (by omega) hi
  · intro j hj h0 h11
    have all : ∀ i : BitVec 5, i.toNat < 16 → i ≠ 0 → i ≠ 11 →
        i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨
        i = 10 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by decide +kernel
    rcases all j hj h0 h11 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact r1.trans (frame 17 (by decide))
    · exact r2.trans (frame 11 (by decide))
    · exact r3.trans (frame 13 (by decide))
    · exact r4.trans (frame 20 (by decide))
    · exact r5.trans (frame 8 (by decide))
    · exact r6.trans (frame 10 (by decide))
    · exact r7.trans (frame 9 (by decide))
    · exact r8.trans (frame 7 (by decide))
    · exact r9.trans (frame 6 (by decide))
    · exact r10.trans (frame 5 (by decide))
    · exact r12.trans (frame 3 (by decide))
    · exact r13.trans (frame 2 (by decide))
    · exact r14.trans (frame 1 (by decide))
    · exact r15.trans (frame 0 (by decide))

theorem scheduledNetDeny (o : Ordinary r) (hw : Hardware r) (e : DenyEntry r k slot old nr)
    (hn : ServiceNr nr) (no : NetDenied (M r k) (Roles.procAddr slot)) :
    ∃ stop, DenyResult r k stop slot 0xffffffffffffffff := by
  have a0 := enterDeny o e
  have denied : NetDenied (M r (k+27)) (Roles.procAddr slot) := by
    have cur := readTrap (p := 0x20d1f0) (n := 32) a0.flow (by decide)
    have state := readTrap (p := 0x20d4c0) (n := 32) a0.flow (by decide)
    have cap := readTrap (p := 0x20d4d0) (n := 32) a0.flow (by decide)
    unfold D at cur state cap
    unfold NetDenied
    rw [cur, state, cap]; exact no
  obtain ⟨_, z⟩ := dispatchNetDeny o a0.input hn denied
  exact resumeDenied o hw e a0 z

theorem scheduledFsDeny (o : Ordinary r) (hw : Hardware r) (e : DenyEntry r k slot old nr)
    (hn : FsNr nr) (no : D r k (Roles.procAddr slot + 0x2c4) 32 = 0) :
    ∃ stop, DenyResult r k stop slot 0xfffffffffffffff3 := by
  have a0 := enterDeny o e
  have := procAddr_val slot
  have pos : (Roles.procAddr slot + 0x2c4).toNat = (Roles.procAddr slot).toNat + 0x2c4 :=
    Pipes.small_add (a := Roles.procAddr slot) (i := 0x2c4) (by omega)
  obtain ⟨_, z⟩ := dispatchFsDeny o a0.input hn ((readTrap a0.flow (by omega)).trans no)
  exact resumeDenied o hw e a0 z

theorem scheduledForkDeny (o : Ordinary r) (hw : Hardware r) (e : DenyEntry r k slot old 22)
    (no : D r k (Roles.procAddr slot + 0x2c8) 32 = 0) :
    ∃ stop, DenyResult r k stop slot 0xffffffffffffffff := by
  have a0 := enterDeny o e
  have := procAddr_val slot
  have pos : (Roles.procAddr slot + 0x2c8).toNat = (Roles.procAddr slot).toNat + 0x2c8 :=
    Pipes.small_add (a := Roles.procAddr slot) (i := 0x2c8) (by omega)
  have z := dispatchForkDeny o a0.input ((readTrap a0.flow (by omega)).trans no)
  exact resumeDenied o hw e a0 z

end Dispatch
end JobChannel.HTTPS.Agent.Low
