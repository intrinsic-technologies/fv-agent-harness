import Harness.Proofs.RamfsInstall
import Harness.Proofs.RamfsClear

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

namespace BootFS

def keyBytes (len : Word) := min len.toNat 0x800000
def nblks (len : Word) := (keyBytes len + 4095) / 4096
def mapAddr (j : Nat) : Word := num (0x429300 + 8*(j/64))
def entryAddr (j : Nat) : Word := num (0x226c18 + 4*j)

def BindMask (x : Word) : Prop :=
  RangeMask 0x226bb8 8 x ∨ RangeMask 0x226c18 8192 x ∨ RangeMask 0x429300 256 x

structure Bound (m : Ram) (n : Nat) : Prop where
  count : n ≤ 2048
  entries : ∀ i < 2048, memLoad m (entryAddr i) 32 = if i < n then BitVec.ofNat 32 (i+1) else 0
  bitmap : ∀ i < 2^24, bitSet m i = decide (i < n)

theorem nblks_le (len : Word) : nblks len ≤ 2048 := by unfold nblks keyBytes; omega

theorem entry_val {j : Nat} (hj : j < 2048) : (entryAddr j).toNat = 0x226c18 + 4*j := by
  unfold entryAddr num
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem map_val {j : Nat} (hj : j < 2^24) : (mapAddr j).toNat = 0x429300 + 8*(j/64) := by
  unfold mapAddr num
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

private theorem away {a p : Word} {n w : Nat} {m : Ram} {value : BitVec n}
    (ha : a.toNat + w / 8 ≤ 0x1600000) (hp : p.toNat + n / 8 ≤ 0x1600000)
    (disj : a.toNat + w / 8 ≤ p.toNat ∨ p.toNat + n / 8 ≤ a.toNat) :
    memLoad (memStore m p value) a w = memLoad m a w :=
  memLoad_after_store_disjoint w (fun _ _ => rfl) ha hp disj

def bindOne (m : Ram) (j : Nat) : Ram :=
  memStore (memStore m (mapAddr j) (memLoad m (mapAddr j) 64 ||| ((1#64) <<< (j%64))))
    (entryAddr j) (BitVec.ofNat 32 (j+1))

theorem Bound.advance {m : Ram} {j : Nat} (b : Bound m j) (lt : j < 2048) :
    Bound (bindOne m j) (j+1) := by
  have a := entry_val lt
  have c := map_val (j := j) (by omega)
  let w := memLoad m (mapAddr j) 64 ||| ((1#64) <<< (j%64))
  refine ⟨by omega,?_,?_⟩
  · intro i hi
    have d := entry_val hi
    unfold bindOne
    by_cases e : i = j
    · subst i
      rw [memLoad_memStore _ _ (by decide) (by decide),ite_eq_left (by omega)]
    · rw [away (by omega) (by omega) (by omega),away (by omega) (by omega) (by omega),
        b.entries i hi]
      simp only [show (i < j+1) = (i < j) from propext (by omega)]
  · intro i hi
    have d := map_val hi
    change (memLoad (memStore (memStore m (mapAddr j) w) (entryAddr j) (BitVec.ofNat 32 (j+1)))
      (mapAddr i) 64).getLsbD (i%64) = _
    rw [away (by omega) (by omega) (by omega)]
    have bit : (memLoad m (mapAddr i) 64).getLsbD (i%64) = decide (i < j) := b.bitmap i hi
    by_cases eq : i/64 = j/64
    · have same : mapAddr i = mapAddr j := by unfold mapAddr; rw [eq]
      rw [same] at bit ⊢
      rw [memLoad_memStore _ _ (by decide) (by decide)]
      unfold w
      rw [BitVec.getLsbD_or,bit,BitVec.getLsbD_shiftLeft]
      simp only [BitVec.getLsbD_one]
      by_cases e : i = j
      · subst i; simp; omega
      · by_cases lt' : i < j
        · simp [lt',show i < j+1 by omega]
        · have neq : i%64 - j%64 ≠ 0 := by omega
          simp [neq,lt',show ¬ i < j+1 by omega]
    · rw [away (by omega) (by omega) (by omega),bit]
      have hh : (i < j) = (i < j+1) := propext (by omega)
      simp only [hh]

theorem Bound.size {m : Ram} {n : Nat} (b : Bound m n) (v : Word) :
    Bound (memStore m 0x226bb8 v) n := by
  refine ⟨b.count,?_,?_⟩
  · intro i hi
    have a := entry_val hi
    rw [away (by omega) (by decide) (.inr (by change 0x226bb8 + 8 ≤ _; omega))]
    exact b.entries i hi
  · intro i hi
    have a := map_val hi
    change (memLoad (memStore m 0x226bb8 v) (mapAddr i) 64).getLsbD _ = _
    rw [away (by omega) (by decide) (.inr (by change 0x226bb8 + 8 ≤ _; omega))]
    exact b.bitmap i hi

private theorem small {j : Nat} (hj : j ≤ 0x1000000) : (num j).toNat = j := by
  unfold num; rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

private theorem mapEq {j : Nat} (lt : j < 2048) :
    (num j >>> 6 <<< 3) + 0x429300 = mapAddr j := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,small (by omega),
    map_val (by omega),Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  change (_ + 0x429300) % 2^64 = _
  omega

private theorem entryEq {j : Nat} (lt : j < 2048) :
    (0x40d0 : Word) + (num j <<< 2) + 0x222b48 = entryAddr j := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_shiftLeft,small (by omega),
    entry_val lt,Nat.shiftLeft_eq]
  change ((0x40d0 + _) % 2^64 + 0x222b48) % 2^64 = _
  omega

private theorem countEq {j : Nat} (lt : j < 2048) :
    shiftCount 64 ((num j).setWidth 8) = j%64 := by
  change ((num j).setWidth 8).toNat % 64 = _
  rw [BitVec.toNat_setWidth,small (by omega)]
  omega

private def Finished (r : KernelRun) (k : Nat) (root sp len : Word) : Prop :=
  ∃ l v, Segment r k l root BindMask v ∧ v.pc = 0x203b41 ∧ v.g 4 = sp ∧
    Bound v.ram (nblks len) ∧ memLoad v.ram 0x226bb8 64 = num (keyBytes len)

private theorem bindLoop (o : Ordinary r) (live : Tables (r.state k).cpu.external)
    (len : Word) (fuel : Nat) {j : Nat} (room : nblks len ≤ j + fuel)
    (lt : j < nblks len) (s : Segment r k l root BindMask v) (pc : v.pc = 0x203b10)
    (base : v.g 6 = 0x40d0) (cnt : v.g 2 = num (nblks len)) (cur : v.g 1 = num j)
    (ax : v.g 0 = num (keyBytes len)) (b : Bound v.ram j) :
    Finished r k root (v.g 4) len := by
  induction fuel generalizing j l v with
  | zero => omega
  | succ n ih =>
    have cap := nblks_le len
    have bd : j < 2048 := by omega
    have a := s.next o i203b10 pc trivial
    have c := a.next o i203b15 rfl trivial
    have d := c.next o i203b18 rfl trivial
    have e := d.next o i203b1b rfl trivial
    have f := e.next o i203b1f rfl (by
      change WritableBytes _ ((v.g 1 >>> 6 <<< 3) + 0x429300) 8 (locked BindMask)
      rw [cur,mapEq bd]
      have ma := map_val (j := j) (by omega)
      apply areaWrite (e.area live (by omega) (by omega)) rfl
      intro z hz
      have az := Pipes.small_add (a := mapAddr j) (i := z) (by omega)
      exact .inr (.inr (by change 0x429300 ≤ _ ∧ _ < 0x429300+256; omega)))
    have g := f.next o i203b27 rfl trivial
    have h := g.next o i203b2b rfl (by
      change WritableBytes _ (v.g 6 + (v.g 1 <<< 2) + 0x222b48) 4 (locked BindMask)
      rw [cur,base,entryEq bd]
      have ma := entry_val bd
      apply areaWrite (g.area live (by omega) (by omega)) rfl
      intro z hz
      have az := Pipes.small_add (a := entryAddr j) (i := z) (by omega)
      exact .inr (.inl (by change 0x226c18 ≤ _ ∧ _ < 0x226c18+8192; omega)))
    have i := h.next o i203b32 rfl trivial
    have u := i.next o i203b35 rfl trivial
    have w := u.next o i203b38 rfl rfl
    have inc : v.g 1 + 1 = num (j+1) := by rw [cur]; exact (BitVec.ofNat_add _ _).symm
    have step : Bound (memStore (memStore v.ram ((v.g 1 >>> 6 <<< 3) + 0x429300)
        (memLoad v.ram ((v.g 1 >>> 6 <<< 3) + 0x429300) 64 |||
          ((1#64) <<< shiftCount 64 ((v.g 1).setWidth 8))))
        (v.g 6 + (v.g 1 <<< 2) + 0x222b48) ((v.g 1 + 1).setWidth 32)) (j+1) := by
      rw [inc,cur,base,mapEq bd,entryEq bd,countEq bd]
      have val : (num (j+1)).setWidth 32 = BitVec.ofNat 32 (j+1) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth,small (by omega),BitVec.toNat_ofNat]
      rw [val]
      exact b.advance bd
    by_cases last : nblks len = j+1
    · have a' := w.next o i203b3a (by
        change (if !(condHolds 4 (cmpSpec (v.g 2) (v.g 1 + 1))) then 0x203b10 else 0x203b3a) = (0x203b3a : Word)
        rw [cnt,inc,last,condHolds_4,cmpSpec_ZF,beq_self_eq_true]; rfl) (by
        change WritableBytes _ (v.g 6 + 0x222ae8) 8 (locked BindMask)
        rw [base]
        apply areaWrite (w.area live (by decide) (by decide)) rfl
        intro z hz
        have az := Pipes.small_add (a := 0x226bb8) (i := z) (by change 0x226bb8+z < 0x1600000; omega)
        change (0x226bb8 + BitVec.ofNat 64 z).toNat = 0x226bb8 + z at az
        exact .inl (by change 0x226bb8 ≤ (0x226bb8 + BitVec.ofNat 64 z).toNat ∧
          (0x226bb8 + BitVec.ofNat 64 z).toNat < 0x226bb8 + 8; omega))
      refine ⟨_,_,a',rfl,rfl,?_,?_⟩
      · rw [last]
        have ad : v.g 6 + 0x222ae8 = 0x226bb8 := by rw [base]; rfl
        exact (show ∀ (m : Ram), Bound m (j+1) → Bound (memStore m (v.g 6 + 0x222ae8) (v.g 0)) (j+1) from
          fun _ z => by rw [ad]; exact z.size _) _ step
      · have load (m : Ram) : memLoad (memStore m (v.g 6 + 0x222ae8) (v.g 0)) 0x226bb8 64 =
            num (keyBytes len) := by
          rw [base,show (0x40d0 : Word) + 0x222ae8 = 0x226bb8 by decide,
            memLoad_memStore _ _ (by decide) (by decide),ax]
        exact load _
    · have neq : num (nblks len) ≠ num (j+1) := by
        intro eq
        have val := congrArg BitVec.toNat eq
        rw [small (by omega),small (by omega)] at val
        exact last val
      have result := ih (j := j+1) (by omega) (by omega) w (by
        change (if !(condHolds 4 (cmpSpec (v.g 2) (v.g 1 + 1))) then 0x203b10 else 0x203b3a) = (0x203b10 : Word)
        rw [cnt,inc,condHolds_4,cmpSpec_ZF,beq_eq_false_iff_ne.mpr neq]; rfl) base cnt inc ax step
      exact result

private theorem clipped (len : Word) :
    (if condHolds 2 (cmpSpec len (0x800000#64)) then len else (0x800000#64)) = num (keyBytes len) := by
  change (if decide (len.toNat < 0x800000) then len else 0x800000) = _
  by_cases h : len.toNat < 0x800000
  · rw [decide_eq_true h, keyBytes,Nat.min_eq_left (by omega)]
    apply BitVec.eq_of_toNat_eq; unfold num; rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt len.isLt]; rfl
  · rw [decide_eq_false h,keyBytes,Nat.min_eq_right (by omega)]; rfl

private theorem rounded (len : Word) : (num (keyBytes len) + 4095) >>> 12 = num (nblks len) := by
  have bd : keyBytes len ≤ 0x800000 := Nat.min_le_right _ _
  have cap := nblks_le len
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,BitVec.toNat_add,small (by omega),small (by omega),
    Nat.shiftRight_eq_div_pow]
  change (keyBytes len + 4095) % 2^64 / 4096 = _
  rw [Nat.mod_eq_of_lt (by omega)]; rfl

private theorem bindStart (o : Ordinary r) (h : Reached r k root 0x203adb) (map : Direct.Mapped r k root)
    (live : Tables (r.state k).cpu.external) (si : reg (stage r k) 6 = 2)
    (empty : Bound (r.state k).cpu.external 0) (size : memLoad (r.state k).cpu.external 0x226bb8 64 = 0) :
    Finished r k root (reg (stage r k) 4) (reg (stage r k) 1) := by
  let len := reg (stage r k) 1
  have a := beginSegment BindMask h map
  have b := a.next o i203adb rfl trivial
  have c := b.next o i203ae2 rfl trivial
  have d := c.next o i203ae7 rfl rfl
  have e := d.next o i203aeb rfl trivial
  have f := e.next o i203aee rfl rfl
  by_cases zero : len = 0
  · refine ⟨_,_,f,?_,rfl,?_,?_⟩
    · change (if (len &&& len == 0) then 0x203b41 else 0x203af0) = (0x203b41 : Word)
      rw [zero]; decide
    · change Bound _ (nblks len); rw [zero]; exact empty
    · change memLoad _ _ _ = num (keyBytes len); rw [zero]; exact size
  have g := f.next o i203af0 (by
    change (if (len &&& len == 0) then 0x203b41 else 0x203af0) = (0x203af0 : Word)
    rw [BitVec.and_self,beq_eq_false_iff_ne.mpr zero]; rfl) trivial
  have i := g.next o i203af7 rfl trivial
  have j := i.next o i203afb rfl trivial
  have u := j.next o i203b02 rfl trivial
  have w := u.next o i203b04 rfl trivial
  have pos : 0 < nblks len := by
    have nz : len.toNat ≠ 0 := fun hn => zero (BitVec.eq_of_toNat_eq hn)
    unfold nblks keyBytes; omega
  refine bindLoop o live len (nblks len) (j := 0) (by omega) pos w rfl ?_ ?_ ?_ (clipped len) empty
  · change BitVec.ofInt 64 ((reg (stage r k) 6).toInt * (0x2068#64).toInt) = 0x40d0
    rw [si]; decide
  · change ((if condHolds 2 (cmpSpec len (0x800000#64)) then len else (0x800000#64)) + 4095) >>> 12 = _
    rw [clipped,rounded]
  · change (((len.setWidth 32) ^^^ (len.setWidth 32)).setWidth 64) = 0
    rw [BitVec.xor_self]; rfl

theorem Bound.transport {m m' : Ram} {n : Nat} (b : Bound m n)
    (eq : ∀ x : Word, 0x226c18 ≤ x.toNat → x.toNat < 0x629300 → m'[x]? = m[x]?) :
    Bound m' n := by
  refine ⟨b.count,?_,?_⟩
  · intro i hi
    have ad := entry_val hi
    refine (memLoad_eq_of_bytes m' m (entryAddr i) 32 ?_).trans (b.entries i hi)
    intro j hj
    have := Pipes.small_add (a := entryAddr i) (i := j) (by omega)
    exact eq _ (by omega) (by omega)
  · intro i hi
    have ad := map_val hi
    change (memLoad m' (mapAddr i) 64).getLsbD _ = _
    rw [memLoad_eq_of_bytes m' m (mapAddr i) 64 (by
      intro j hj
      have := Pipes.small_add (a := mapAddr i) (i := j) (by omega)
      exact eq _ (by omega) (by omega))]
    exact b.bitmap i hi

theorem ramfs_init_bind (o : Ordinary r) (h : Reached r k root 0x203adb) (map : Direct.Mapped r k root)
    (live : Tables (r.state k).cpu.external) (si : reg (stage r k) 6 = 2)
    (empty : Bound (r.state k).cpu.external 0) (size : memLoad (r.state k).cpu.external 0x226bb8 64 = 0) :
    let len := reg (stage r k) 1
    ∃ l, Reached r l root 0x203b41 ∧ reg (stage r l) 4 = reg (stage r k) 4 ∧
      Bound (r.state l).cpu.external (nblks len) ∧
      lengthOf (r.state l).cpu.external 2 = num (keyBytes len) ∧ Flow r k l BindMask := by
  obtain ⟨l,v,seg,pc,sp,b,z⟩ := bindStart o h map live si empty size
  exact ⟨l,seg.dest pc,(seg.model.regs 4).trans sp,b.transport (fun x _ hi =>
    seg.model.mem x (.inl (by omega))),
    (seg.load (a := 0x226bb8) (n := 64) (by decide)).trans z,seg.flow⟩

variable {m m' : Ram} {len : Word}

def workAddr : Word := 0x4292f0

structure Initialized (m : Ram) (len : Word) : Prop where
  headers : ∀ i : Slot, i.val < 4 → initData m i (bootMode i) (bootUid i) (bootParent i)
  vacant : ∀ i : Slot, 4 ≤ i.val → ident m i = 0
  parents : ∀ i : Slot, (field m i 24).toNat < 256
  others : ∀ i : Slot, i.val ≠ 2 → ∀ j < 2048, block m i j = 0
  counter : memLoad m 0x4292e0 64 = 5
  hint : memLoad m 0x4292e8 64 = 0
  work : memLoad m workAddr 32 = 3
  bound : Bound m (nblks len)
  size : lengthOf m 2 = num (keyBytes len)

theorem keyBlock (m : Ram) (j : Nat) (h : j < 2048) :
    block m 2 j = memLoad m (entryAddr j) 32 := by
  have ptr : node 2 + num (104 + 4*j) = entryAddr j := by
    apply BitVec.eq_of_toNat_eq
    rw [blockAddr _ _ h,entry_val h]
    change 0x226bb0+104+4*j = _
    omega
  unfold block field; rw [ptr]

theorem Initialized.keyPrivate (p : Initialized m len) :
    field m 2 20 = 0 ∧ field m 2 16 &&& 7 = 0 ∧
    accessBits (field m 2 16) (field m 2 20) 2 = 0 := by
  obtain ⟨_,mode,uid,_⟩ := p.headers 2 (by decide)
  rw [uid,mode]; decide

theorem bindLimits {x : Word} (h : BindMask x) :
    (0x226bb8 ≤ x.toNat ∧ x.toNat < 0x226bc0) ∨
    (0x226c18 ≤ x.toNat ∧ x.toNat < 0x228c18) ∨
    (0x429300 ≤ x.toNat ∧ x.toNat < 0x429400) := h

theorem initialized_of_bind {check : Slot → Word → Prop} (prev : Progress m 4 check)
    (frame : ∀ (x : Word), x.toNat < 0x1600000 → ¬ BindMask x →
      ¬ RangeMask workAddr 4 x → m'[x]? = m[x]?)
    (work : memLoad m' workAddr 32 = 3)
    (b : Bound m' (nblks len)) (size : lengthOf m' 2 = num (keyBytes len)) :
    Initialized m' len := by
  have keep (a : Word) (n : Nat) (off : a.toNat+n/8 ≤ 0x226bb8 ∨
      (0x226bc0 ≤ a.toNat ∧ a.toNat+n/8 ≤ 0x226c18) ∨
      (0x228c18 ≤ a.toNat ∧ a.toNat+n/8 ≤ 0x4292f0)) :
      memLoad m' a n = memLoad m a n := by
    apply memLoad_eq_of_bytes
    intro j hj
    have := Pipes.small_add (a := a) (i := j) (by omega)
    exact frame _ (by omega) (by intro hm; have := bindLimits hm; omega)
      (by intro hm; have : 0x4292f0 ≤ _ := hm.1; omega)
  have fld (i : Slot) (o : Nat) (lo : 16 ≤ o) (hi : o ≤ 32) :
      field m' i o = field m i o := by
    have := field_val i o (by omega); have := i.isLt
    exact keep _ _ (by omega)
  have id (i : Slot) : ident m' i = ident m i := by
    have := node_val i; have := i.isLt
    exact keep _ _ (by omega)
  refine ⟨?_,fun i h => (id i).trans (prev.free i h (by omega)),?_,?_,
    (keep _ _ (by decide)).trans (prev.next (by decide)),
    (keep _ _ (by decide)).trans (prev.hint (by decide)),work,b,size⟩
  · intro i h
    unfold initData
    rw [id,fld i 16 (by decide) (by decide),fld i 20 (by decide) (by decide),
      fld i 24 (by decide) (by decide),fld i 28 (by decide) (by decide),fld i 32 (by decide) (by decide)]
    exact (prev.ready i h).hdr
  · intro i
    rw [fld i 24 (by decide) (by decide)]
    by_cases hi : i.val < 4
    · rw [(prev.ready i hi).hdr.2.2.2.1,bootParent]; split <;> decide
    · rw [(prev.rest i (by omega)).1]; decide
  · intro i ne j hj
    have := blockAddr i j hj; have := i.isLt; have := node_val i
    refine (keep (node i + num (104+4*j)) 32 (by omega)).trans ?_
    by_cases hi : i.val < 4
    · exact (prev.ready i hi).empty j hj
    · exact (prev.rest i (by omega)).2 j hj

theorem sizes_of_bind {m₀ : Ram} (prev : Progress m 4 (fun i w => w = lengthOf m₀ i))
    (frame : ∀ (x : Word), x.toNat < 0x1600000 → ¬ BindMask x →
      ¬ RangeMask workAddr 4 x → m'[x]? = m[x]?) (i : Slot) (ne : i.val ≠ 2) :
    lengthOf m' i = if i.val < 4 then 0 else lengthOf m₀ i := by
  have keep (a : Word) (n : Nat) (off : a.toNat+n/8 ≤ 0x226bb8 ∨
      (0x226bc0 ≤ a.toNat ∧ a.toNat+n/8 ≤ 0x226c18) ∨
      (0x228c18 ≤ a.toNat ∧ a.toNat+n/8 ≤ 0x4292f0)) :
      memLoad m' a n = memLoad m a n := by
    apply memLoad_eq_of_bytes
    intro j hj
    have := Pipes.small_add (a := a) (i := j) (by omega)
    exact frame _ (by omega) (by intro hm; have := bindLimits hm; omega)
      (by intro hm; have : 0x4292f0 ≤ _ := hm.1; omega)
  have := field_val i 8 (by decide)
  have := i.isLt
  have same : lengthOf m' i = lengthOf m i := keep (node i + num 8) 64 (by omega)
  rw [same]
  split
  · rename_i h; exact (prev.ready i h).size
  · exact prev.sizes i (by omega)

theorem ramfs_init_full (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (entry : Entry r k root 0x2037f0 sp ret) (map : Direct.Mapped r k root)
    (cold : Cold (r.state k).cpu.external)
    (lit : Literals (r.state k).cpu.external) :
    ∃ u, SyscallResult r k u root ret sp (reg (stage r u) 0) (arena sp noneMask) ∧
      Initialized (r.state u).cpu.external (reg (stage r k) 7) ∧
      ∀ i : Slot, i.val ≠ 2 → lengthOf (r.state u).cpu.external i =
        if i.val < 4 then 0 else lengthOf (r.state k).cpu.external i := by
  have abi : ClearABI r root := memsetInode o
  obtain ⟨_,_,s,pc,ptr,bp,saved,same,di,_⟩ := initStart o room entry map noneMask
  obtain ⟨_,_,s,pc,ptr,bp,saved,z,len⟩ := init0 o room abi s pc ptr bp saved (Progress.startWith
    (check := fun i w => w = lengthOf (r.state k).cpu.external i) cold same (fun _ _ => rfl)) di
  obtain ⟨_,_,s,pc,ptr,bp,saved,z,len,pr⟩ := init1 o room abi lit s pc ptr bp saved z len
  obtain ⟨_,_,s,pc,ptr,bp,saved,z,len,pr⟩ := init2 o room abi lit s pc ptr bp saved z len pr
  obtain ⟨l,v,s,pc,ptr,bp,saved,z,len,si,ax⟩ := init3 o room abi lit s pc ptr bp saved z len pr
  have s := s.castReg 5 (down sp 8) bp
  have s := s.castReg 0 3 ax
  have s := s.next o i203ad1 pc (s.writeFS room workAddr 4 (by decide) (by decide))
  let m₁ := memStore v.ram workAddr (3#32)
  have s := s.castRam m₁ rfl
  have s := s.next o i203ad7 rfl (by
    change Readable _ (down sp 8 + (-num 56)) 8
    rw [offs]; exact (s.room room).read 64 8 (by decide) (by decide))
  have stack : KeepsTop v.ram m₁ sp := KeepsTop.store room (.inl (by decide))
  have clen := s.seen 1 (reg (stage r k) 7) (by
    change memLoad m₁ (down sp 8 + (-num 56)) 64 = _
    rw [offs]; exact (stack _ (by decide)).trans len)
  have clean : Bound (r.state (l+2)).cpu.external 0 := by
    refine ⟨by decide,?_,?_⟩
    · intro j hj
      have := entry_val hj
      rw [s.load (by omega),ite_eq_right (Nat.not_lt_zero j)]
      have h := (z.ready 2 (by decide)).empty j hj
      rw [keyBlock _ _ hj] at h
      change memLoad m₁ _ _ = _
      unfold m₁
      rw [awayLoad (by omega) (by decide) (.inl (by change _ ≤ 0x4292f0; omega))]
      exact h
    · intro j hj
      have := map_val hj
      change (memLoad _ (mapAddr j) 64).getLsbD _ = _
      rw [s.load (by omega)]
      change (memLoad m₁ _ _).getLsbD _ = _
      unfold m₁
      rw [awayLoad (by omega) (by decide) (.inr (by change 0x4292f4 ≤ _; omega))]
      exact (z.clear j hj).trans (decide_eq_false (Nat.not_lt_zero j)).symm
  have size : memLoad (r.state (l+2)).cpu.external 0x226bb8 64 = 0 := by
    rw [s.load (by decide)]
    change memLoad m₁ _ _ = _
    unfold m₁
    rw [awayLoad (by decide) (by decide) (by decide)]
    exact (z.ready 2 (by decide)).size
  obtain ⟨t,dest,rsp,b,key,fl⟩ := ramfs_init_bind o (s.dest rfl) s.map (tablesAt s room)
    (s.seen 6 2 si) clean size
  rw [clen] at b key
  have small (x : Word) (h : BindMask x) : x.toNat < 0x1600000 := by have := bindLimits h; omega
  have s' := s.rebase dest fl (by intro x h; have := bindLimits h; exact .inr (.inl ⟨by omega,by omega⟩)) small
  have stack' : KeepsTop m₁ (r.state t).cpu.external sp := by
    intro d hd
    have := room.addr d (by omega); have := room.lo; have := room.hi
    apply s.callLoad fl _ _ (by omega)
    intro j hj hit
    have := Pipes.small_add (a := down sp d) (i := j) (by omega)
    have hh := bindLimits hit
    unfold num at hh; omega
  obtain ⟨u,abi',eq⟩ := initFinish o room entry.low s' rfl (rsp.trans (s.seen _ _ ptr))
    ((stack.trans stack').frame saved) (by
      intro j hj ne bad
      rw [callee_saved_mem] at hj
      rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | contradiction | exact False.elim (bad (by decide)))
  have frame : ∀ (x : Word), x.toNat < 0x1600000 → ¬ BindMask x →
      ¬ RangeMask workAddr 4 x → (r.state u).cpu.external[x]? = v.ram[x]? := by
    intro x hx off miss
    have hp : Protected x := .inl hx
    refine (eq x hx).trans ((fl.frame x hp off).trans ((s.model.mem x hp).trans ?_))
    change m₁[x]? = _
    apply memStore_getElem?_of_ne
    intro j hj e
    have := Pipes.small_add (a := workAddr) (i := j) (by change 0x4292f0+j < _; omega)
    rw [e] at this
    exact miss ⟨by omega,by omega⟩
  refine ⟨u,?_,initialized_of_bind z frame ?_ (b.transport fun x _ hi => eq _ (by omega))
    ((fromBytes (a := 0x226bb8) (n := 64) (by decide) eq).trans key),sizes_of_bind z frame⟩
  · rw [abi'.rax]; exact abi'
  · rw [fromBytes (by decide) eq]
    have keep := s.callLoad fl workAddr 32 (by decide) (by
      intro j hj hit
      have := Pipes.small_add (a := workAddr) (i := j) (by change 0x4292f0+j < _; omega)
      have hh := bindLimits hit
      unfold num at hh
      change _ = 0x4292f0 + j at this; omega)
    exact keep.trans (memLoad_memStore _ _ (by decide) (by decide) _)

theorem ramfs_init (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (entry : Entry r k root 0x2037f0 sp ret) (map : Direct.Mapped r k root)
    (cold : Cold (r.state k).cpu.external)
    (lit : Literals (r.state k).cpu.external) :
    ∃ u, SyscallResult r k u root ret sp (reg (stage r u) 0) (arena sp noneMask) ∧
      Initialized (r.state u).cpu.external (reg (stage r k) 7) := by
  obtain ⟨u,call,init,_⟩ := ramfs_init_full o room entry map cold lit
  exact ⟨u,call,init⟩

end BootFS

end RamfsMut
end JobChannel.HTTPS.Agent.Low
