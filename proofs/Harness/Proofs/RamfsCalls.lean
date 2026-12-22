import Harness.Proofs.RamfsFrames

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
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
namespace RamfsMut
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open Channel
variable {r : KernelRun} {k l : Nat} {root ret sp p q a : Word} {P : Word → Prop}

open Code
variable {v : View}

variable {slot : Fin 16} {m m' : Ram} {d : Nat} {vs : List Word} {x y : Word}

abbrev Caller (r : KernelRun) (l : Nat) (root pc sp ret : Word) :=
  Entry r l root pc sp ret

def ResolveABI (r : KernelRun) (root : Word) :=
  ∀ (l : Nat) (t b : Word) (slot : Fin 16) (buf par target leaf : Word),
    Caller r l root 0x203f10 b t → Direct.Mapped r l root → Tables (r.state l).cpu.external →
    reg (stage r l) 7 = Roles.procAddr slot → reg (stage r l) 2 = buf → reg (stage r l) 1 = par →
    reg (stage r l) 8 = target → reg (stage r l) 9 = leaf →
    ∃ u, ResolveUserCb r l u root t b slot (reg (stage r l) 6) buf par target leaf

def PutABI (r : KernelRun) (root : Word) :=
  ∀ (l : Nat) (t b : Word) (i : Slot),
    Caller r l root 0x2032e0 b t → Direct.Mapped r l root → Tables (r.state l).cpu.external →
    lo (stage r l) 7 = ix i → ∃ u, RamfsInodePutCb r l u root t b i

def TruncateABI (r : KernelRun) (root : Word) :=
  ∀ (l : Nat) (t b : Word) (i : Slot),
    Caller r l root 0x203270 b t → Direct.Mapped r l root → Tables (r.state l).cpu.external →
    lo (stage r l) 7 = ix i → ∃ u, RamfsTruncateCb r l u root t b i

def ChildrenABI (r : KernelRun) (root : Word) :=
  ∀ (l : Nat) (t b : Word), Caller r l root 0x204900 b t → Direct.Mapped r l root →
    Tables (r.state l).cpu.external → (lo (stage r l) 7).toNat < 256 →
    ∃ u, DirHasChildrenCb r l u root t b (lo (stage r l) 7)

def AllocABI (r : KernelRun) (root : Word) :=
  ∀ (l : Nat) (t b : Word), Caller r l root 0x203b60 b t → Direct.Mapped r l root →
    Tables (r.state l).cpu.external → (lo (stage r l) 7).toNat < 256 →
    reg (stage r l) 6 = 0x629400 → ∃ u out, InodeAllocCb r l u root t b out

theorem Segment.tables (s : Segment r k l root P v) (room : Room (r.state k).cpu.external sp) :
    Tables (r.state l).cpu.external := fun a lo hi => s.flow.live _ (.inl (by omega)) (room.tables a lo hi)

theorem Segment.caller (s : Segment r k l root P v) (room : Room (r.state k).cpu.external sp)
    (p t : Word) (d : Nat) (bd : d ≤ 96) (low : t.toNat < 2^32)
    (pc : v.pc = p) (b : v.g 4 = down sp d) (top : memLoad v.ram (down sp d) 64 = t) :
    Caller r l root p (down sp d) t :=
  ⟨s.dest pc,s.seen _ _ b,(s.load (room.cell d bd).hi).trans top,low⟩

theorem Segment.pres (s : Segment r k l root P v) {u : Nat} {Q : Word → Prop}
    (res : SyscallResult r l u root ret sp y Q) (j : Gpr)
    (hj : j = 3 ∨ j = 5 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15) :
    reg (stage r u) j = v.g j := by
  apply s.saved res
  · rw [callee_saved_mem]; rcases hj with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · rcases hj with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem Segment.skip {u : Nat} {Q : Word → Prop}
    (s : Path r k l root sp P v) (room : Room (r.state k).cpu.external sp)
    (res : SyscallResult r l u root ret (down sp d) y (callMask (down sp d) Q))
    (bd : d ≤ 96) (off : InRamfs Q) :
    Path r k u root sp P (Code.initial r u ret) :=
  s.afterCall room res bd (fun x h => .inr (.inl (off x h)))
    (fun x h => Nat.lt_trans (off x h).2 (by decide))

theorem Segment.keepFrame {u : Nat} {Q : Word → Prop}
    (s : Segment r k l root P v) (room : Room (r.state k).cpu.external sp)
    (res : SyscallResult r l u root ret (down sp d) y (callMask (down sp d) Q))
    (bd : d ≤ 96) (off : ∀ x, Q x → x.toNat < 0x1200000)
    (saved : Spills v.ram sp vs) (lim : 8*vs.length ≤ d) :
    Spills (r.state u).cpu.external sp vs := by
  have := room.lo; have := room.addr d bd
  apply s.spills res.flow room saved (by omega)
  rintro x lo hi (⟨_,h⟩|h)
  · omega
  · have := off _ h; omega

theorem Segment.localEq {u : Nat} {Q : Word → Prop}
    (s : Segment r k l root P v) (room : Room (r.state k).cpu.external sp)
    (res : SyscallResult r l u root ret (down sp d) y (callMask (down sp d) Q))
    (bd : d ≤ 96) (off : ∀ x, Q x → x.toNat < 0x1200000)
    (i n : Nat) (lim : n/8 ≤ i) (le : i ≤ d) :
    memLoad (r.state u).cpu.external (down sp i) n = memLoad v.ram (down sp i) n := by
  have := room.lo; have := room.hi; have := room.addr d bd; have := room.addr i (by omega)
  apply s.callLoad res.flow _ _ (by omega)
  intro j hj
  have := Pipes.small_add (a := down sp i) (i := j) (by omega)
  unfold num
  rintro (⟨_,h⟩|h)
  · omega
  · have := off _ h; omega

theorem truncArea (i : Slot) : InRamfs (truncateMask i) := by
  have := node_val i; have := i.isLt
  have a : (node i+8).toNat = (node i).toNat+8 := Pipes.small_add (a := node i) (i := 8) (by omega)
  have b : (node i+104).toNat = (node i).toNat+104 := Pipes.small_add (a := node i) (i := 104) (by omega)
  rintro x (⟨l,h⟩|⟨l,h⟩|⟨l,h⟩)
  · exact ⟨by omega,by omega⟩
  · exact ⟨by omega,by omega⟩
  · change 0x429300 ≤ _ at l; change _ < 0x429300+0x200000 at h
    exact ⟨by omega,by omega⟩

theorem putArea (m : Ram) (i : Slot) : InRamfs (fun x => releasable m i ∧ forgetMask i x) := by
  have := node_val i; have := i.isLt
  have a : (node i+16).toNat = (node i).toNat+16 := Pipes.small_add (a := node i) (i := 16) (by omega)
  have b : (node i+40).toNat = (node i).toNat+40 := Pipes.small_add (a := node i) (i := 40) (by omega)
  rintro x ⟨_,h|⟨l,h⟩|⟨l,h⟩|⟨l,h⟩⟩
  · exact truncArea _ _ h
  all_goals exact ⟨by omega,by omega⟩

theorem allocArea (out : Option Slot) : InRamfs (allocMask out) := by
  rintro x ⟨i,_,⟨l,h⟩|⟨l,h⟩⟩
  · have := node_val i; have := i.isLt; exact ⟨by omega,by omega⟩
  · change 0x4292e0 ≤ _ at l; change _ < 0x4292e0+8 at h
    exact ⟨by omega,by omega⟩

theorem InRamfs.low (h : InRamfs P) : ∀ x, P x → x.toNat < 0x1200000 :=
  fun x h' => Nat.lt_trans (h x h').2 (by decide)

def RawResult (m : Ram) (sp : Word) (par tgt : Nat) (leaf status : Word) :=
  (status = 0 ∨ status.msb = true) ∧ (status = 0 →
    (memLoad m (down sp par) 32).toNat < 256 ∧
    (memLoad m (down sp tgt) 32 = 0xffffffff ∨ (memLoad m (down sp tgt) 32).toNat < 256) ∧
    ∃ n ≤ 60, memLoad m (leaf + num n) 8 = 0)

def regKept (g g' : Gpr → Word) := ∀ j : Gpr,
  j = 3 ∨ j = 5 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 → g' j = g j

theorem resolveCall (cb : ResolveABI r root) (room : Room (r.state k).cpu.external sp)
    (s : Path r k l root sp P v) (slot : Fin 16) (d par tgt : Nat) (buf leaf t : Word)
    (bd : d ≤ 96) (a : 4 ≤ par ∧ par ≤ d) (b : 4 ≤ tgt ∧ tgt ≤ d) (p1 : 8*vs.length+4 ≤ par+8)
    (p2 : 8*vs.length+4 ≤ tgt+8) (p3 : 8*vs.length ≤ d)
    (lo : 0x629300 ≤ buf.toNat) (hi : buf.toNat+256 ≤ 0x629980)
    (lo' : 0x629300 ≤ leaf.toNat) (hi' : leaf.toNat+61 ≤ 0x629980)
    (entry : Caller r l root 0x203f10 (down sp d) t)
    (saved : Spills v.ram sp vs)
    (di : v.g 7 = Roles.procAddr slot) (dx : v.g 2 = buf) (cx : v.g 1 = down sp par)
    (r8 : v.g 8 = down sp tgt) (r9 : v.g 9 = leaf) :
    ∃ u, Path r k u root sp P (Code.initial r u t) ∧
      reg (stage r u) 4 = down sp d + 8 ∧ regKept v.g (reg (stage r u)) ∧
      Spills (r.state u).cpu.external sp vs ∧
      sameArea v.ram (r.state u).cpu.external 0x20d000 0x629300 ∧
      RawResult (r.state u).cpu.external sp par tgt leaf (reg (stage r u) 0) ∧
      (∀ i n : Nat, n/8 ≤ i → i ≤ d → par+ n/8 ≤ i → tgt + n/8 ≤ i →
        memLoad (r.state u).cpu.external (down sp i) n = memLoad v.ram (down sp i) n) ∧
      sameArea v.ram (r.state u).cpu.external 0x629300 (min buf.toNat leaf.toNat) := by
  obtain ⟨u,z⟩ := cb l t _ slot buf _ _ leaf entry s.map (s.tables room) (s.seen _ _ di)
    (s.seen _ _ dx) (s.seen _ _ cx) (s.seen _ _ r8) (s.seen _ _ r9)
  have h := z.result
  unfold resolveMask at h
  rw [z.args.2.2.1,z.args.2.2.2.1,z.args.2.2.2.2.1,z.args.2.2.2.2.2] at h
  have := room.lo; have := room.hi; have := room.addr d bd
  have := room.addr par (by omega); have := room.addr tgt (by omega)
  refine ⟨u,s.afterCall room h bd ?_ ?_,h.rsp,s.pres h,s.spills h.flow room saved (by omega) ?_,
    s.sameArea h.flow (by decide) ?_,⟨z.status,z.success⟩,?_,s.sameArea h.flow (by omega) ?_⟩
  · rintro x (⟨l,h⟩|⟨l,h⟩|⟨l,h⟩|⟨l,h⟩)
    · exact .inr (.inl ⟨by omega,by omega⟩)
    · exact .inl ⟨by omega,by omega⟩
    · exact .inl ⟨by omega,by omega⟩
    · exact .inr (.inl ⟨by omega,by omega⟩)
  · rintro x (⟨_,h⟩|⟨_,h⟩|⟨_,h⟩|⟨_,h⟩) <;> omega
  · rintro x l h (⟨_,e⟩|⟨_,e⟩|⟨_,e⟩|⟨_,e⟩|⟨_,e⟩) <;> omega
  · rintro x l h (⟨e,_⟩|⟨e,_⟩|⟨e,_⟩|⟨e,_⟩|⟨e,_⟩) <;> omega
  · intro i n sm le a' b'
    have := room.addr i (by omega)
    apply s.callLoad h.flow _ _ (by omega)
    intro j hj
    have := Pipes.small_add (a := down sp i) (i := j) (by omega)
    unfold num
    rintro (⟨_,e⟩|⟨_,e⟩|⟨e,_⟩|⟨e,_⟩|⟨_,e⟩) <;> omega
  · rintro x l h (⟨e,_⟩|⟨e,_⟩|⟨e,_⟩|⟨e,_⟩|⟨e,_⟩) <;> omega

theorem localDisp (sp : Word) (d : Nat) : down sp 8 + (-num d) = down sp (8+d) :=
  down_disp sp 8 d

theorem Segment.pushSlot (s : Path r k l root sp P v) (room : Room (r.state k).cpu.external sp)
    (i : Site) (o : Ordinary r) (pc : v.pc = i.pc) (t p : Word) (n : Nat)
    (bd : n+8 ≤ 96) (ptr : v.g 4 = down sp n)
    (gd : StackSlot v (locked (arena sp P)) → i.guard v (locked (arena sp P)))
    (e : i.step v = v.push p t) :
    Path r k (l+1) root sp P
      ⟨p,put v.g 4 (down sp (n+8)),memStore v.ram (down sp (n+8)) t,0,false⟩ := by
  have z := s.next o i pc (gd ((s.room room).push n bd ptr))
  rw [e,View.push,View.write,ptr,show down sp n - 8 = down sp (n+8) from down_sub sp n 8] at z
  exact z

theorem stackSame {n : Nat} {b : BitVec n} (h : Room (r.state k).cpu.external sp)
    (d : Nat) (hd : d ≤ 96) (size : n/8 ≤ d) :
    sameArea m (memStore m (down sp d) b) 0x20d000 0x629980 := by
  have := h.addr d hd; have := h.lo; have := h.hi
  exact sameArea.store (by omega) (.inr (by omega))

theorem stackAway {n w : Nat} {b : BitVec n} (h : Room (r.state k).cpu.external sp)
    {i d : Nat} (hi : i ≤ 96) (hd : d ≤ 96) (size : n/8 ≤ d) (size' : w/8 ≤ i)
    (disj : d+w/8 ≤ i ∨ i+n/8 ≤ d) :
    memLoad (memStore m (down sp d) b) (down sp i) w = memLoad m (down sp i) w := by
  have := h.addr i hi; have := h.addr d hd; have := h.hi
  exact awayLoad (by omega) (by omega) (by omega)

def Deny (r : KernelRun) (k : Nat) := memLoad (r.state k).cpu.external (fsFlag r k) 32 = 0

theorem capabilityRead (room : Room (r.state k).cpu.external sp)
    (di : reg (stage r k) 7 = Roles.procAddr slot) :
    Backed (r.state k).cpu.external (fsFlag r k) 4 := by
  have := Dispatch.procAddr_val slot; have := slot.isLt
  have ad : (fsFlag r k).toNat = (Roles.procAddr slot).toNat + 708 := by
    unfold fsFlag; rw [di]; exact Pipes.small_add (a := Roles.procAddr slot) (i := 708) (by omega)
  refine ⟨by omega,by unfold ceiling; omega,?_⟩
  intro i hi
  have := Pipes.small_add (a := fsFlag r k) (i := i) (by omega)
  exact room.tables _ (by omega) (by omega)

theorem enablePC {m : Ram} (a t f : Word) (yes : memLoad m a 32 ≠ 0) :
    (if condHolds 4 (cmpSpec (memLoad m a 32) (0#32)) then t else f) = f := by
  have ne : memLoad m a 32 ≠ 0#32 := yes
  rw [condHolds_4,cmpSpec_ZF,beq_eq_false_iff_ne.mpr ne]; rfl

theorem splitPC (s : Segment r k l root P v) (b : Bool) (t f : Word)
    (eq : v.pc = if b then t else f) :
    (v.pc = t ∧ b = true) ∨ (v.pc = f ∧ b = false) := by
  have _ := s.reach
  cases b
  · exact .inr ⟨eq,rfl⟩
  · exact .inl ⟨eq,rfl⟩

theorem xorLow (z : Word) : (z.setWidth 32 ^^^ z.setWidth 32).setWidth 64 = 0 := by
  rw [BitVec.xor_self]; rfl

theorem idx32 (i : Slot) : (num i.val).setWidth 32 = ix i := by
  rw [←ix_ext,lo_of_setWidth64]

def noTarget : Word := 0xffffffff

theorem indexPC (x : U32) (t f : Word) :
    (if condHolds 4 (cmpSpec (x.setWidth 64) noTarget) then t else f) =
      (if x = 0xffffffff then t else f) := by
  rw [condHolds_4,cmpSpec_ZF]
  by_cases eq : x = 0xffffffff
  · rw [eq,ite_eq_left rfl]
    change (if noTarget == noTarget then t else f) = _
    rw [beq_self_eq_true]; rfl
  have ne : x.setWidth 64 ≠ noTarget := fun e => eq ((lo_of_setWidth64 x).symm.trans (congrArg (BitVec.setWidth 32) e))
  rw [beq_eq_false_iff_ne.mpr ne,ite_eq_right eq]; rfl

theorem zeroPC (x t f : Word) :
    (if x &&& x == 0 then t else f) = if x = 0 then t else f := by
  simp only [BitVec.and_self,beq_iff_eq]

theorem nonzeroPC (x t f : Word) :
    (if !(x &&& x == 0) then t else f) = if x = 0 then f else t := by
  rw [BitVec.and_self]
  by_cases e : x = 0
  · rw [ite_eq_left e,e,beq_self_eq_true]; rfl
  · rw [ite_eq_right e,beq_eq_false_iff_ne.mpr e]; rfl

theorem signPC (x t f : Word) :
    (if (x &&& x).msb then t else f) = if x.msb then t else f := by rw [BitVec.and_self]

theorem notSign (x : Nat) (h : x < 256) : (num x).msb = false := by
  rw [BitVec.msb_eq_decide,num_val _ (by omega),decide_eq_false (by omega)]

theorem restrictArea {a b : Nat} (f : sameArea m m' a b) (x y : Nat) (l : a ≤ x) (h : y ≤ b) :
    sameArea m m' x y := fun _ x y => f _ (by omega) (by omega)

end RamfsMut
end JobChannel.HTTPS.Agent.Low
