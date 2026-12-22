import Harness.Proofs.CallbackWiring
import Harness.Proofs.RamfsCoreOps
import Harness.Proofs.RamfsReadWrite
import Harness.Proofs.RamfsModel
import Harness.Proofs.RamfsQueryEnd
import Harness.Proofs.RamfsPut
import Harness.Proofs.RamfsInit
import Harness.Proofs.RamfsOpen
import Harness.Proofs.RamfsMutate
import Harness.Proofs.FileReadWrite
import Harness.Proofs.UnmapAll
import Harness.Proofs.VmFsBase
import Harness.Proofs.VmLookup
import Harness.Proofs.VmMap
import Harness.Proofs.VmRemove
import Harness.Proofs.ProcReset
import Harness.Proofs.BootResetRoles
import Harness.Proofs.SysExecve
import Harness.Proofs.NicAdminBridge

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace JobChannel.HTTPS.Agent.Release

open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Low Low.Loop Low.Channel Unified
open Low.Sched (M D R)
open Low.Direct (Flow StackPart Protected)

variable {r : KernelRun} {k l depth : Nat} {root ret sp : Word} {s : Fin 16}

private theorem resident {m : Ram} (t : RamfsMut.Tables m) : Ramfs.Resident m :=
  fun x lo hi => t x (by omega) (by omega)

private theorem toCall {pc v : Word} {P Q : Word → Prop}
    (e : Entering r k root pc ret depth)
    (z : SyscallResult r k l root ret (R r k 4) v P)
    (sub : ∀ x, P x → RamfsMut.callMask (R r k 4) Q x) :
    RamfsMut.Call r k l root pc ret (R r k 4) Q :=
  ⟨e.dest,rfl,e.stack.words.first,⟨z.dest,z.rsp,rfl,z.callee,z.flow.allow sub⟩⟩

theorem ramfsPermCb (o : Ordinary r) (e : Entering r k root 0x203250 ret 1)
    (i : Fin 256) (arg : R r k 7 = RamfsMut.node i) (t : RamfsMut.Tables (M r k)) :
    RamfsMut.RamfsPermCb r k (k+14) root ret (R r k 4) i := by
  have z := Ramfs.ramfs_perm o e i arg (resident t)
  exact ⟨toCall e z (fun _ => Or.inl),arg,z.rax⟩

def CallSpace (r : KernelRun) (root pc : Word) (n : Nat) :=
  ∀ {k sp ret}, RamfsMut.Caller r k root pc sp ret → Direct.Mapped r k root →
    RamfsMut.Tables (M r k) → Cell (M r k) sp ∧ Space (M r k) sp n

private theorem enter {pc : Word} (a : CallSpace r root pc depth)
    (e : RamfsMut.Caller r k root pc sp ret) (map : Direct.Mapped r k root)
    (t : RamfsMut.Tables (M r k)) : Entering r k root pc ret depth := by
  obtain ⟨cell,room⟩ := a e map t
  refine ⟨e.reach,Stack.start ?_ ?_,e.low⟩
  · rw [e.ptr]; exact room
  · rw [e.ptr]; exact ⟨cell,e.val⟩

theorem dirHasChildrenCb (o : Ordinary r) (a : CallSpace r root 0x204900 1) :
    RamfsMut.ChildrenABI r root := by
  intro k ret sp e map t _
  have h := enter a e map t
  obtain ⟨l,v,z,yes,no⟩ := Ramfs.dir_has_children o h (resident t)
  refine ⟨l,?_,rfl,?_,?_⟩
  · rw [← e.ptr]
    exact toCall h z (fun _ => Or.inl)
  · rw [z.rax]
    by_cases found : Ramfs.hasChild (M r k) (lo (stage r k) 7) 1
    · exact .inr (yes.mpr found)
    · exact .inl (no.mpr found)
  · rw [z.rax,yes]
    constructor
    · rintro ⟨i,hi,hit⟩
      exact ⟨i,by omega,hit⟩
    · rintro ⟨i,hi,hit⟩
      exact ⟨i,by omega,hit⟩

private theorem clipped (f : Nat → BitVec 8) (b : Nat) :
    ∃ n ≤ b, ∀ j, j ≤ n → j < b → (f j = 0 ↔ j = n) := by
  induction b with
  | zero => exact ⟨0,by decide,by intros; omega⟩
  | succ b ih =>
    obtain ⟨n,le,h⟩ := ih
    by_cases eq : n = b
    · subst n
      by_cases zero : f b = 0
      · refine ⟨b,by omega,fun j hj _ => ?_⟩
        by_cases e : j = b
        · subst j; exact ⟨fun _ => rfl,fun _ => zero⟩
        exact h j hj (by omega)
      · refine ⟨b+1,by omega,fun j _ hj => ?_⟩
        by_cases e : j = b
        · subst j; exact iff_of_false zero (by omega)
        exact iff_of_false (mt (h j (by omega) (by omega)).mp e) (by omega)
    exact ⟨n,by omega,fun j hj _ => h j hj (by omega)⟩

private theorem source {m : Ram} (t : RamfsMut.Tables m) (sp : Word) :
    ∃ n, ∀ i, Ramfs.FirstFree m i → Ramfs.NameSource m sp i 0x629400 n := by
  obtain ⟨n,lim,z⟩ := clipped (Ramfs.nameByte m 0x629400) 60
  refine ⟨n,fun i _ => ⟨lim,?_,z⟩⟩
  intro d _ hd
  have loc : ((0x629400 : Word)+num d).toNat = 0x629400+d :=
    Pipes.small_add (a := 0x629400) (i := d) (by change 0x629400+d < _; omega)
  have := Ramfs.inodeAt_val i
  have := i.isLt
  refine ⟨⟨by omega,by unfold ceiling; omega,?_⟩,by omega,?_⟩
  · intro j hj
    have := Pipes.small_add (a := (0x629400 : Word)+num d) (i := j) (by omega)
    exact t _ (by omega) (by omega)
  · unfold Ramfs.allocFrame Ramfs.slotRange StackPart RangeMask
    change ¬ (_ ∨ _ ∨ 0x4292e0 ≤ _ ∧ _ < 0x4292e0 + 8)
    omega

private theorem refZero {i : Fin 256} {n : Nat} (a : Ramfs.NewInode r k l i n) :
    RamfsMut.field (M r l) i 32 = 0 := by
  let m := M r l
  let x := Ramfs.inodeAt i + num 32
  refine (memLoad_eq_of_bytes m (memStore m x (0#32)) x 32 ?_).trans
    (memLoad_memStore m x (by decide) (by decide) _)
  intro j hj
  rw [memStore_getElem?_self m _ (0#32) (by decide) j hj]
  have zb : storedByte (0#32) j = 0 :=
    (by decide : ∀ u : Fin 4, storedByte (0#32) u.val = 0) ⟨j,hj⟩
  change m[Ramfs.inodeAt i + num 32 + num j]? = some _
  rw [BitVec.add_assoc,num, num,← BitVec.ofNat_add,zb]
  exact a.zeros (32+j) (by omega) (by omega)

theorem inodeAllocCb (o : Ordinary r) (a : CallSpace r root 0x203b60 11) :
    RamfsMut.AllocABI r root := by
  intro k ret sp e map t _ si
  have h := enter a e map t
  obtain ⟨n,input⟩ := source t (R r k 4)
  rw [← si] at input
  rcases Ramfs.inode_alloc o h (resident t) input with ⟨bad,l,z⟩ | ⟨good,i,l,first,z,new⟩
  · refine ⟨l,none,?_,z.rax,⟨fun _ => ?_,fun _ => rfl⟩,by intros; contradiction⟩
    · rw [← e.ptr]; exact toCall h z (fun _ => Or.inl)
    · exact bad.imp_right (fun full j nz => full j (by omega))
  · refine ⟨l,some i,?_,z.rax,⟨by intro bad; contradiction,?_⟩,?_⟩
    · rw [← e.ptr]
      exact toCall h z fun _ hit => hit.imp_right (fun p => ⟨i,rfl,p⟩)
    · rintro (bad|full)
      · exact False.elim (good bad)
      · exact False.elim (full i (Nat.ne_of_gt first.nonzero) first.free)
    · intro j eq
      cases eq
      have inp := input i first
      obtain ⟨size,blocks⟩ := new.empty
      refine ⟨Nat.ne_of_gt first.nonzero,first.free,fun j nz => first.earlier j (by omega),
        new.id,new.next.trans (congrArg (· + 1) new.id.symm),BitVec.eq_of_toNat_eq size,
        new.modeSet,new.uidSet,new.parSet,new.linkSet,refZero new,?_,
        fun j hj => BitVec.eq_of_toNat_eq (blocks j hj)⟩
      refine ⟨n,new.limit,?_,new.nul,fun j hj => ⟨?_,new.name j hj⟩⟩
      · by_cases eq : n = 60
        · exact .inl eq
        exact .inr ((inp.zero n (by omega) (by have := new.limit; omega)).mpr rfl)
      · exact mt (inp.zero j (by omega) (by have := new.limit; omega)).mp (by omega)

section Path
open RamfsPath RamfsPath.Spec RamfsPath.End

structure PathInput (m : Ram) (who : Fin 16) (src : Word) : Prop where
  pages : CharPages m who src 256
  name : ∃ xs, UserPath m who src xs ∧ 0 < xs.length
  tree : Tree m
  cwdBound : cwd m who < 256

structure ResolveAccess (r : KernelRun) (root : Word) : Prop where
  stack : CallSpace r root 0x203f10 23
  inputs : ∀ {k sp ret s}, RamfsMut.Caller r k root 0x203f10 sp ret → Direct.Mapped r k root →
    RamfsMut.Tables (M r k) → R r k 7 = Roles.procAddr s →
    R r k 2 = pathA ∧ R r k 9 = leafA ∧ PathInput (M r k) s (R r k 6) ∧
    Workspace (M r k) (workPtr sp) ∧ Outputs (M r k) (workPtr sp) (R r k 1) (R r k 8)

private theorem publishedBounds {m : Ram} {p q : Word} {ans : Resolution}
    (well : WellFormed ans) (pub : Published m p q ans) :
    (status ans = 0 ∨ (status ans).msb = true) ∧
    (status ans = 0 → (memLoad m p 32).toNat < 256 ∧
      (memLoad m q 32 = 0xffffffff ∨ (memLoad m q 32).toNat < 256) ∧
      ∃ n ≤ 60, memLoad m (leafA + num n) 8 = 0) := by
  cases ans with
  | error e =>
    rw [WellFormed] at well
    rcases well with rfl|rfl|rfl|rfl <;> exact ⟨.inr (by decide),by intro bad; cases bad⟩
  | ok d target leaf =>
    rw [WellFormed] at well
    rw [Published] at pub
    obtain ⟨bd,bt,bl⟩ := well
    obtain ⟨hd,ht,name⟩ := pub
    refine ⟨.inl rfl,fun _ => ⟨?_,?_,leaf.length,bl,?_⟩⟩
    · rw [hd,BitVec.toNat_ofNat]; omega
    · rw [ht]
      cases target with
      | none => exact .inl rfl
      | some j =>
        have := bt j rfl
        right
        rw [target32,BitVec.toNat_ofNat]; omega
    · exact (name _ (Nat.le_refl _)).trans (by simp [keyByte])

theorem resolveUserCb (o : Ordinary r) (a : ResolveAccess r root) :
    RamfsMut.ResolveABI r root := by
  intro k ret sp s buf par target leaf e map t di dx cx r8 r9
  subst buf par target leaf
  have h := enter a.stack e map t
  obtain ⟨b,f,path,w,out⟩ := a.inputs e map t di
  obtain ⟨xs,name,ne⟩ := path.name
  rw [← e.ptr] at w out
  obtain ⟨l,z,pub,_⟩ := resolve_user_direct o h map di rfl b f rfl rfl path.pages name ne
    path.tree path.cwdBound w out
  unfold R at b f
  have bounds := publishedBounds (resolve_bounded path.tree path.cwdBound xs) pub
  refine ⟨l,?_,⟨di,rfl,rfl,rfl,rfl,rfl⟩,?_,?_⟩
  · rw [← e.ptr]
    apply toCall h z
    unfold RamfsMut.callMask RamfsMut.resolveMask
    rw [b,f]
    rintro x (st | (p | q) | (u | v))
    · exact .inl st
    · exact .inr (.inl p)
    · exact .inr (.inr (.inr (.inr q)))
    · exact .inr (.inr (.inl u))
    · exact .inr (.inr (.inr (.inl v)))
  · rw [z.rax]; exact bounds.1
  · rw [z.rax,f]; exact bounds.2

structure ExecPathAccess (r : KernelRun) (root : Word) (depth : Nat) : Prop where
  inputs : ∀ {k sp bp s}, Reached r k root 0x205010 → R r k 4 = sp →
    Contains (M r k) sp 0x2019b0 → Space (M r k) sp depth → R r k 7 = Roles.procAddr s →
    R r k 5 = bp → R r k 2 = bp + (0xcc#8).signExtend 64 →
    Direct.Mapped r k root ∧ Window (M r k) sp ∧ Data (M r k) ∧
    PathInput (M r k) s (R r k 6) ∧ LowArea (M r k) (R r k 2) 4 ∧
    0x629300 ≤ (R r k 2).toNat ∧ sp.toNat+8 ≤ (R r k 2).toNat ∧
    0x1200000 ≤ (R r k 2).toNat ∧ (R r k 2).toNat + 4 ≤ (bp-40).toNat
  abi : ∀ {k l v}, Reached r k root 0x205010 →
    Complete r k l root 0x2019b0 v .none (End.ExecWrites (R r k 4) (R r k 2) v) →
    (∀ j, callee j → j ≠ 4 → R r l j = R r k j) ∧
    StableOutside r k l pathBuffers (ExecScratch (R r k 5 - 40))

private theorem narrow {P Q : Word → Prop} (fl : Flow r k l P) (a : StableOutside r k l P Q) :
    Flow r k l Q := by
  have stable (x : Word) (p : P x) (q : ¬ Q x) : ∀ u, k ≤ u → u ≤ l → (M r u)[x]? = (M r k)[x]? := by
    intro u
    induction u with
    | zero => intro le _; rw [Nat.eq_zero_of_le_zero le]
    | succ u ih =>
      intro le hi
      by_cases h : k ≤ u
      · exact (a u h hi x p q).trans (ih h (by omega))
      · rw [show k = u+1 by omega]
  refine ⟨fl.order,fl.quiet,fl.fixed,?_,?_,fl.live⟩
  · intro j lo hi x low off
    by_cases hit : P x
    · exact a j lo hi x hit off
    exact fl.tick j lo hi x low hit
  · intro x hx off
    by_cases hit : P x
    · exact stable x hit off l fl.order (Nat.le_refl _)
    exact fl.frame x hx hit

theorem resolveExecCb (o : Ordinary r) (a : ExecPathAccess r root depth) :
    ResolveExecCb r root depth := by
  intro k sp bp base s h ptr top room di rbp dx eq
  obtain ⟨map,w,data,path,mem,lo,sep,bot,hi⟩ := a.inputs h ptr top room di rbp dx
  obtain ⟨xs,name,ne⟩ := path.name
  subst sp bp base
  obtain ⟨l,z,_⟩ := ramfs_resolve_exec_direct o h map w top (by decide) data di rfl path.pages
    name ne path.tree path.cwdBound rfl mem lo (.inl sep)
  obtain ⟨keep,stable⟩ := a.abi h z
  refine ⟨l,_,z.dest,z.ptr,z.value,keep,narrow z.flow ?_⟩
  intro j jl jh x hit off
  rcases hit with (stack|buf)|⟨_,out⟩
  · exact False.elim (off (.inl ⟨stack.1,by have := stack.2; omega⟩))
  · exact stable j jl jh x buf off
  · exact False.elim (off (.inl ⟨Nat.le_trans bot out.1,Nat.lt_of_lt_of_le out.2 hi⟩))

end Path

structure MutationAccess (r : KernelRun) (root : Word) : Prop where
  path : ResolveAccess r root
  allocation : CallSpace r root 0x203b60 11
  scan : CallSpace r root 0x204900 1
  release : PutAccess r root

theorem mutationCallbacks (o : Ordinary r) (a : MutationAccess r root) :
    RamfsMut.OpenABI r root ∧ RamfsMut.ChildrenABI r root :=
  ⟨⟨resolveUserCb o a.path,inodeAllocCb o a.allocation,ramfsInodePutCb o a.release,
    ramfsTruncateCb o a.release⟩,dirHasChildrenCb o a.scan⟩

open ElfExec (FileData)

namespace ReadTargets
open Low.Ramfs
section

variable {r : KernelRun} {k l n : Nat} {root sp : Word} {m m' : Ram}
  {i i' : Slot} {off done pos b j : Nat} {src dst : Nat → Word}

open _root_.JobChannel.HTTPS.Agent.Low.Direct
  (virtualAt copyClobbers stackBelow)

private theorem copyPageWide {wr : Bool} (o : Ordinary r)
    (h : Reached r k root (copyPC wr)) (map : Direct.Mapped r k root)
    (room : Space (r.state k).cpu.external sp 2) (ptr : reg (stage r k) 4 = sp)
    (batch : ElfExec.Batch (r.state k).cpu.external src dst n)
    (di : reg (stage r k) 7 = virtualAt (dst 0)) (si : reg (stage r k) 6 = virtualAt (src 0))
    (dx : reg (stage r k) 2 = num n) (pos : 0 < n) (cap : n ≤ 4096) :
    let l := k+(10+5*n)
    Reached r l root (copyNext wr) ∧ reg (stage r l) 4 = sp ∧
      (∀ j, j ∉ copyClobbers → reg (stage r l) j = reg (stage r k) j) ∧
      ElfExec.Moved r k l src dst n (StackPart sp) := by
  have entry : Pushed r k root 0x206e60 (sp-8) (copyNext wr) := by
    cases wr
    · exact call o (p := 0x2033fe) h (by rw [ptr]) room.fst 0x3a5d
        (by constructor; decide; decide; kernel_rfl) (by decide)
    · exact call o (p := 0x2035b9) h (by rw [ptr]) room.fst 0x38a2
        (by constructor; decide; decide; kernel_rfl) (by decide)
  have bound := stackBelow room.fst
  have size := room.fst.hi
  have front := Flow.push entry (Nat.le_of_eq bound)
  obtain ⟨back,stack,regs,moved⟩ := ElfExec.memcpyAny (ret := copyNext wr) o entry.dest
    (map.keep entry.high) (entry.keep room.rest.fst) entry.ptr ⟨entry.keep entry.entry,entry.top⟩
    (by cases wr <;> decide) (batch.grow front)
    ((entry.regs 7 (by decide)).trans di) ((entry.regs 6 (by decide)).trans si)
    ((entry.regs 2 (by decide)).trans dx) pos cap
  have widen : ∀ x, StackPart (sp-8) x → StackPart sp x :=
    fun _ hx => ⟨hx.1,by have := hx.2; omega⟩
  dsimp only
  rw [show k+(10+5*n) = k+1+7+5*n+2 by omega]
  refine ⟨back,stack.trans (BitVec.sub_add_cancel _ _),?_,
    ?_⟩
  · exact fun j ne => (regs j ne).trans (entry.regs j (fun eq => ne (by rw [eq]; decide)))
  · have mv := moved.weaken widen
    refine ⟨(front.allow fun _ => Or.inl).trans mv.flow,?_⟩
    intro j hj
    have place := batch.source.place j hj
    refine (mv.copied j hj).trans (front.frame _ place.protectedByte ?_)
    unfold ElfExec.Place at place
    unfold StackPart
    omega
end

section
variable {r : KernelRun} {k l n pos : Nat} {root p : Word} {m : Ram}

private theorem wordValue {n : Nat} (h : n < 2^64) : (num n).toNat = n := by
  rw [num,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]

private theorem numSub {a b : Nat} (small : a < 2^64) (le : b ≤ a) :
    num a - num b = num (a-b) := by
  apply BitVec.eq_of_toNat_eq
  rw [sub_word_toNat (by rw [wordValue small,wordValue (by omega)]; exact le),
    wordValue small,wordValue (by omega),wordValue (by omega)]

private theorem numShl (x shift : Nat) (small : x < 2^64) :
    num x <<< shift = num (x*2^shift) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,wordValue small,Nat.shiftLeft_eq]
  rfl

private theorem numShr (x shift : Nat) (small : x < 2^64) :
    num x >>> shift = num (x/2^shift) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,wordValue small,Nat.shiftRight_eq_div_pow,
    wordValue (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) small)]

private theorem pageOffset (x : Nat) (small : x < 2^32) :
    (((num x).setWidth 32 &&& 4095).setWidth 64) = num (x%4096) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,BitVec.toNat_and,BitVec.toNat_setWidth,wordValue (by omega),
    Nat.mod_eq_of_lt small,show (4095 : BitVec 32).toNat = 2^12-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
  rfl

private theorem maskOffset (o : Ordinary r) (h : Reached r k root 0x203411) :
    Changed r k root 0x203416 0 ((lo (stage r k) 0 &&& 4095).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x203416
    (and_eax_imm32_effect_step 0x203411 4095)
    (and_eax_imm32_effect_exact 0x203411 4095)
    h.pc (by constructor; decide; decide; kernel_rfl) rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

private theorem add64 (o : Ordinary r) (h : Reached r k root p)
    (rex modrm : UInt8) (hr : RexWPrefix rex.toBitVec) (hm : modrmMod modrm = 3)
    (part : Slice p [rex,0x01,modrm]) :
    let dst := gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)
    let src := gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm)
    Changed r k root (p+3) dst (reg (stage r k) dst + reg (stage r k) src) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h (p+3)
    (add_r64_r64_effect_step p rex modrm hr hm)
    (add_r64_r64_effect_exact p rex modrm hr hm) h.pc part rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg _,.flags,.rip]; simp; exact ne) rfl

private theorem cmov64 (o : Ordinary r) (h : Reached r k root p)
    (cond : BitVec 4) (rex modrm : UInt8) (hr : RexWPrefix rex.toBitVec) (hm : modrmMod modrm = 3)
    (part : Slice p [rex,0x0f,cmovOpcode cond,modrm]) :
    let dst := gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm)
    let src := gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)
    Changed r k root (p+4) dst (if cc (stage r k) cond then reg (stage r k) src else reg (stage r k) dst) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h (p+4)
    (cmov_r64_r64_effect_step p cond rex hr modrm hm (cc (stage r k) cond))
    (cmov_r64_r64_effect_exact p cond rex hr modrm hm (cc (stage r k) cond)) ⟨h.pc,rfl⟩ part rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg _,.rip]; simp; exact ne) rfl

private theorem blockShift (o : Ordinary r) (h : Reached r k root 0x2033d2) :
    Changed r k root 0x2033d6 1 (reg (stage r k) 1 <<< 12) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x2033d6
    (shl_r64_imm8_effect_step 0x2033d2 0x48 0xe1 12 (by decide) rfl rfl)
    (shl_r64_imm8_effect_exact 0x2033d2 0x48 0xe1 12 (by decide) rfl rfl)
    h.pc (by constructor; decide; decide; kernel_rfl) rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

private theorem poolBase (o : Ordinary r) (h : Reached r k root 0x2033d6)
    (rd : Backed (r.state k).cpu.external 0x20d000 8) :
    Changed r k root 0x2033dd 1 (reg (stage r k) 1 + pool (r.state k).cpu.external) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have rd := rd.busData
  obtain ⟨t,step,e⟩ := plain h 0x2033dd
    (add_r64_m64_effect_step_data 0x2033d6 0x48 (by decide) 1 (.rip 0x9c23) (by decide) rfl rfl)
    (add_r64_m64_effect_exact_data 0x2033d6 0x48 (by decide) 1 (.rip 0x9c23) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ (by constructor; decide; decide; kernel_rfl) rfl rfl
  have val : reg t 1 = reg (stage r k) 1 + memLoad (stage r k).external 0x20d000 64 := e.writes
  rw [Backed.load (n:=64) rd,stage_ram] at val
  exact Fetched.change step o val fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

private theorem directBase (o : Ordinary r) (h : Reached r k root 0x2033e4) :
    Changed r k root 0x2033ee 6 Direct.directOffset := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x2033ee
    (mov_r64_imm64_effect_step 0x2033e4 0x48 0xbe (by decide)
      (by unfold MovImmOpcode; decide) 0xffff800000000000)
    (mov_r64_imm64_effect_exact 0x2033e4 0x48 0xbe (by decide)
      (by unfold MovImmOpcode; decide) 0xffff800000000000)
    h.pc (by constructor; decide; decide; kernel_rfl) rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

end

section
variable {r : KernelRun} {k l n d off : Nat} {root sp dst : Word} {i : Slot}

private theorem prepareCount (o : Ordinary r) (s : ReadCursor r l root sp dst i off n d)
    (lt : d < n) (bound : off+n ≤ 8388608) :
    Reached r (l+10) root 0x20342f ∧ Still r l (l+10) ∧
    (∀ j, j ∈ readRegs → reg (stage r (l+10)) j = reg (stage r l) j) ∧
    reg (stage r (l+10)) 0 = num ((off+d)%4096) ∧
    reg (stage r (l+10)) 1 = num ((off+d)/4096) ∧
    reg (stage r (l+10)) 12 = num (chunk (off+d) (n-d)) := by
  have a : Changed r l root 0x20340f 1 (reg (stage r l) 14 + (reg (stage r l) 15 <<< 0) + 0) :=
    lea64Step o s.pc 0x4b (by decide) 1 (.sib 14 (some 15) 0 .none) (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
  have ax : reg (stage r (l+1)) 1 = num (off+d) := by
    rw [a.val,s.done,s.offset]; simp [num_add,Nat.add_comm]
  have b : Changed r (l+1) root 0x203411 0 ((lo (stage r (l+1)) 1).setWidth 64) :=
    mov32RRStep o a.dest 0xc8 rfl (by constructor; decide; decide; kernel_rfl)
  have c := maskOffset o b.dest
  have pos : reg (stage r (l+3)) 0 = num ((off+d)%4096) := by
    rw [c.val,lo,b.val,lo_of_setWidth64,lo,ax,pageOffset _ (by omega)]
  have e : Changed r (l+3) root 0x20341b 2 (num 4096) :=
    mov32Imm32Step o c.dest 0xba (by unfold MovImmOpcode; decide) 4096 (by constructor; decide; decide; kernel_rfl)
  obtain ⟨f,_⟩ := sub64RR o e.dest 0x48 0xc2 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have rem : reg (stage r (l+5)) 2 = num (4096-(off+d)%4096) := by
    change reg (stage r (l+5)) 2 = _
    have ht : reg (stage r (l+5)) 2 = reg (stage r (l+4)) 2 - reg (stage r (l+4)) 0 := f.val
    rw [ht,e.val,e.other 0 (by decide),pos,numSub (by decide) (by omega)]
  have g : Changed r (l+5) root 0x203421 12 (reg (stage r (l+5)) 3) :=
    mov64RRStep o f.dest 0x49 0xdc (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  obtain ⟨h,_⟩ := sub64RR o g.dest 0x4d 0xf4 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have keep (j : BitVec 5) (j0 : j ≠ 0) (j1 : j ≠ 1) (j2 : j ≠ 2) :
      reg (stage r (l+5)) j = reg (stage r l) j := by
    rw [f.other j j2,e.other j j2,c.other j j0,b.other j j0,a.other j j1]
  have remaining : reg (stage r (l+7)) 12 = num (n-d) := by
    have ht : reg (stage r (l+7)) 12 = reg (stage r (l+6)) 12 - reg (stage r (l+6)) 14 := h.val
    rw [ht,g.val,keep 3 (by decide) (by decide) (by decide),s.count,g.other 14 (by decide),
      keep 14 (by decide) (by decide) (by decide),s.done,numSub (by omega) (by omega)]
  obtain ⟨u,uf⟩ := cmp64RRStep o h.dest 0x4c 0xe2 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have v : Changed r (l+8) root 0x20342b 12
      (if cc (stage r (l+8)) 2 then reg (stage r (l+8)) 2 else reg (stage r (l+8)) 12) :=
    cmov64 o u.dest 2 0x4c 0xe2 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have p2 : reg (stage r (l+7)) 2 = num (4096-(off+d)%4096) := by
    rw [h.other 2 (by decide),g.other 2 (by decide),rem]
  have cf : cc (stage r (l+8)) 2 = decide (4096-(off+d)%4096 < n-d) := by
    rw [cc,uf,condHolds_2]
    change decide ((reg (stage r (l+7)) 2).toNat < (reg (stage r (l+7)) 12).toNat) = _
    rw [remaining,p2,wordValue (by omega),wordValue (by omega)]
  have w : Changed r (l+9) root 0x20342f 1 (reg (stage r (l+9)) 1 >>> 12) :=
    (Trap.shr64Imm8Step o v.dest 0x48 0xe9 12 (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)).1
  refine ⟨w.dest,((((((((a.still.trans b.still).trans c.still).trans e.still).trans f.still).trans
    g.still).trans h.still).trans u.still).trans v.still).trans w.still,?_,?_,?_,?_⟩
  · intro j hj
    simp [readRegs] at hj
    have j12 : j ≠ 12 := by rcases hj with h|h|h|h|h|h <;> rw [h] <;> decide
    have j1 : j ≠ 1 := by rcases hj with h|h|h|h|h|h <;> rw [h] <;> decide
    rw [w.other j j1,v.other j j12,u.regs,h.other j j12,g.other j j12,keep j _ j1 _]
    all_goals rcases hj with j|j|j|j|j|j <;> rw [j] <;> decide
  · rw [w.other 0 (by decide),v.other 0 (by decide),u.regs,h.other 0 (by decide),
      g.other 0 (by decide),f.other 0 (by decide),e.other 0 (by decide),pos]
  · rw [w.val,v.other 1 (by decide),u.regs,h.other 1 (by decide),g.other 1 (by decide),
      f.other 1 (by decide),e.other 1 (by decide),c.other 1 (by decide),b.other 1 (by decide),
      ax,numShr _ _ (by omega)]
  · rw [w.other 12 (by decide),v.val,cf,u.regs,u.regs,remaining,p2,chunk]
    split <;> simp at * <;> exact congrArg num (by omega)
end

section
variable {r : KernelRun} {k l n d off t b : Nat} {root sp base : Word} {i : Slot}

structure Output where
  base : Word
  low : 0x629300 ≤ base.toNat
  high : base.toNat + 4096 ≤ 0x1200000 ∨
    (2^32 ≤ base.toNat ∧ base.toNat + 4096 ≤ 2^38)

def Output.byte (io : Output) (j : Nat) := io.base + num j
def Output.addr (io : Output) := Direct.virtualAt io.base

def DisjointPool (m : Ram) (io : Output) (n : Nat) :=
  ∀ b, b ≠ 0 → b ≤ capacity m → ∀ j < 4096,
    (blockAddr m b j).toNat < io.base.toNat ∨ io.base.toNat+n ≤ (blockAddr m b j).toNat

def Present (m : Ram) (io : Output) (n : Nat) :=
  ∀ j < n, (m[io.byte j]?).isSome

def BufferMask (io : Output) (sp : Word) (d n : Nat) (x : Word) : Prop :=
  StackPart sp x ∨ io.base.toNat + d ≤ x.toNat ∧ x.toNat < io.base.toNat + n

variable {io : Output}

private theorem readLoad (f : Flow r k l (BufferMask io base d n)) (a : Word) (bits : Nat)
    (low : a.toNat + bits/8 ≤ 0x629300) :
    memLoad (r.state l).cpu.external a bits = memLoad (r.state k).cpu.external a bits := by
  have := io.low
  have := io.high
  apply flowMemLoadEq f a bits (by omega)
  intro j hj hx
  have := Pipes.small_add (a:=a) (i:=j) (by omega)
  unfold BufferMask StackPart at hx
  omega

structure PagePrepared (io : Output) (r : KernelRun) (l : Nat) (root sp : Word) (b pos d t : Nat) : Prop where
  pc : Reached r l root (if b = 0 then 0x203443 else 0x2033d0)
  ptr : reg (stage r l) 4 = sp
  room : Space (r.state l).cpu.external sp 2
  ax : reg (stage r l) 0 = num (pos%4096)
  cx : reg (stage r l) 1 = num b
  di : reg (stage r l) 7 = io.addr + num d
  cx12 : reg (stage r l) 12 = num t

private theorem read_prepare (o : Ordinary r) (s : ReadCursor r l root sp io.addr i off n d)
    (lt : d < n) (bound : off+n ≤ 8388608) (f : Flow r k l (BufferMask io base 0 n))
    (live : Resident (r.state k).cpu.external) :
    PagePrepared io r (l+15) root sp (blockNo (r.state k).cpu.external i ((off+d)/4096))
      (off+d) d (chunk (off+d) (n-d)) ∧ Still r l (l+15) ∧
    (∀ j, j ∈ readRegs → reg (stage r (l+15)) j = reg (stage r l) j) := by
  obtain ⟨h,st,keep,ax,cx,cnt⟩ := prepareCount o s lt bound
  have pre := f.trans (.plain st)
  have ib := i.isLt
  have loc := inodeAt_val i
  let a := inodeAt i + num (104 + 4*((off+d)/4096))
  have ha : a.toNat = (inodeAt i).toNat + (104 + 4*((off+d)/4096)) :=
    Pipes.small_add (by omega)
  have sub : Changed r (l+10) root 0x203437 1
      (num (ramReadU32 (r.state (l+10)).cpu.external a).toNat) :=
    loadField o h 1 (.sib 13 (some 1) 2 (.d32 0x222b48)) (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
      (by change reg (stage r (l+10)) 13 + (reg (stage r (l+10)) 1 <<< 2) + num 0x222b48 = a
          rw [keep 13 (by decide),s.stride,cx,numShl _ _ (by omega)]
          unfold a inodeAt
          rw [num_add,num_add,num_add]
          exact congrArg num (by omega)) ((live.flow pre).backed (by omega) (by omega))
  let v := memLoad (r.state k).cpu.external a 32
  have v32 : v.toNat < 2^32 := v.isLt
  have val : reg (stage r (l+11)) 1 = v.setWidth 64 := by
    rw [sub.val,num_word_eq_memLoad32,readLoad pre _ _ (by omega)]
  have st1 := st.trans sub.still
  have back := (Flow.plain (P:=fun _ => False) st1).cell s.args.toCell
  have u : Changed r (l+11) root 0x20343b 2 (memLoad (r.state (l+11)).cpu.external sp 64) :=
    Dispatch.load64Step o sub.dest 0x48 (by decide) 2 (.base 5 (.d8 0xd0)) (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
      (by change reg (stage r (l+11)) 5 + (0xd0#8).signExtend 64 = sp
          rw [sub.other 5 (by decide),keep 5 (by decide),s.bp]) back.writable.toBacked
  have dest : reg (stage r (l+12)) 2 = io.addr := by
    rw [u.val,stillMemLoadEq st1 _ _ s.args.hi,s.args.value]
  have w : Changed r (l+12) root 0x20343f 7 (reg (stage r (l+12)) 2 +
      (reg (stage r (l+12)) 14 <<< 0) + 0) :=
    lea64Step o u.dest 0x4a (by decide) 7 (.sib 2 (some 14) 0 .none) (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
  obtain ⟨x,z⟩ := test32SelfStep o w.dest 0xc9 rfl rfl (by constructor; decide; decide; kernel_rfl)
  have flag : cc (stage r (l+14)) 5 = !(decide (v.toNat = 0)) := by
    change cc _ 4 = decide (lo (stage r (l+13)) 1 = 0) at z
    rw [cc,condHolds_5,←condHolds_4,←cc,z,lo,w.other 1 (by decide),u.other 1 (by decide),
      val,lo_of_setWidth64]
    simp
    exact ⟨fun eq => by rw [eq]; rfl,fun eq => BitVec.eq_of_toNat_eq eq⟩
  have y := cond8 o x.dest 5 0x8d _ flag (by constructor; decide; decide; kernel_rfl) (by decide)
  have steps := (((st1.trans u.still).trans w.still).trans x.still).trans y.still
  have keep2 (j : BitVec 5) (j1 : j ≠ 1) (j2 : j ≠ 2) (j7 : j ≠ 7) :
      reg (stage r (l+15)) j = reg (stage r (l+10)) j := by
    rw [y.regs,x.regs,w.other j j7,u.other j j2,sub.other j j1]
  refine ⟨⟨?_,(keep2 4 (by decide) (by decide) (by decide)).trans ((keep 4 (by decide)).trans s.ptr),
    flowSpace (.plain (P:=fun _ => False) steps) s.room,
    (keep2 0 (by decide) (by decide) (by decide)).trans ax,?_,?_,
    (keep2 12 (by decide) (by decide) (by decide)).trans cnt⟩,steps,?_⟩
  · change Reached _ _ _ (if v.toNat = 0 then _ else _)
    split
    · rename_i h0; rw [decide_eq_true h0] at y; exact y.dest
    · rename_i hn; rw [decide_eq_false hn] at y; exact y.dest
  · rw [y.regs,x.regs,w.other 1 (by decide),u.other 1 (by decide),val]
    change v.setWidth 64 = num v.toNat
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,wordValue (by omega),Nat.mod_eq_of_lt (by omega)]
  · rw [y.regs,x.regs,w.val,dest,u.other 14 (by decide),sub.other 14 (by decide),
      keep 14 (by decide),s.done]; simp [num]
  · intro j hj
    refine (keep2 j ?_ ?_ ?_).trans (keep j hj)
    all_goals simp [readRegs] at hj; rcases hj with h|h|h|h|h|h <;> rw [h] <;> decide

end

section
variable {io : Output}
variable {r : KernelRun} {k l n d t pos b : Nat} {root sp : Word} {m : Ram}

structure PageResult (io : Output) (r : KernelRun) (k l : Nat) (root sp : Word)
    (d t : Nat) (data : Nat → UInt8) : Prop where
  pc : Reached r l root 0x203403
  flow : Flow r k l (BufferMask io sp d (d+t))
  keep : ∀ j, j ∈ readSaved → reg (stage r l) j = reg (stage r k) j
  bytes : ∀ j < t, (r.state l).cpu.external[io.byte (d+j)]? = some (data j)

private theorem byteOff (d j : Nat) :
    io.byte d + num j = io.byte (d+j) := by
  change io.base + num d + num j = io.base + num (d+j)
  rw [BitVec.add_assoc,num_add]

private theorem byteLoc {d : Nat} (h : d < 4096) :
    (io.byte d).toNat = io.base.toNat+d := by
  have := io.high
  rw [Output.byte,BitVec.toNat_add,wordValue (by omega),Nat.mod_eq_of_lt (by omega)]

private theorem place {j : Nat} (h : j < 4096) : ElfExec.Place (io.byte j) := by
  have := io.high
  have := io.low
  unfold ElfExec.Place
  rw [byteLoc h]
  omega

private theorem address {j : Nat} (h : j < 4096) :
    Direct.virtualAt (io.byte j) = io.addr + num j := by
  have := io.high
  have val := byteLoc (io := io) h
  unfold Output.addr Direct.virtualAt
  rcases io.high with low|high
  · rw [ite_eq_left (by omega),ite_eq_left (by omega)]
    rfl
  rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  unfold Output.byte
  rw [BitVec.add_assoc,BitVec.add_comm (num j),←BitVec.add_assoc]

private theorem Present.move {n : Nat} {P : Word → Prop}
    (a : Present (M r k) io n) (cap : n ≤ 4096) (f : Flow r k l P) :
    Present (M r l) io n :=
  fun j hj => f.live _ (place (io := io) (j := j) (by omega)).protectedByte (a j hj)

private theorem savedCallee (j : BitVec 5) (hj : j ∈ readSaved) : callee j := by
  simp [readSaved,readRegs] at hj
  rcases hj with h|h|h|h|h|h|h <;> rw [h] <;> decide

private theorem read_hole (o : Ordinary r) (p : PagePrepared io r k root sp 0 pos d t)
    (map : Direct.Mapped r k root) (area : Present (M r k) io n) (positive : 0 < t)
    (le : d+t ≤ n) (cap : n ≤ 4096) :
    ∃ l, PageResult io r k l root sp d t (fun _ => 0) := by
  have := io.low
  have := io.high
  have h : Reached r k root 0x203443 := p.pc
  have a : Changed r k root 0x203445 6 0 := xor32SelfStep o h 0xf6 rfl rfl (by constructor; decide; decide; kernel_rfl)
  have c : Changed r (k+1) root 0x203448 2 (reg (stage r (k+1)) 12) :=
    mov64RRStep o a.dest 0x4c 0xe2 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have st := a.still.trans c.still
  have pre : Flow r k (k+2) (StackPart sp) := .plain st
  have room := flowSpace pre p.room
  have ptr : reg (stage r (k+2)) 4 = sp := by rw [c.other 4 (by decide),a.other 4 (by decide),p.ptr]
  have pushed : Pushed r (k+2) root 0x206ef0 (sp-8) 0x20344d :=
    call o c.dest (by rw [ptr]) room.fst 0x3aa3 (by constructor; decide; decide; kernel_rfl) (by decide)
  have bd := sub8Bound room.fst
  have front := pre.trans (.push pushed bd)
  have ent : Entering r (k+3) root 0x206ef0 0x20344d 1 :=
    ⟨pushed.dest,.start (by rw [pushed.ptr]; exact room.rest.move (fun _ x => pushed.keep x))
      (by rw [pushed.ptr]; exact ⟨pushed.keep pushed.entry,pushed.top⟩),by decide⟩
  have loc := byteLoc (io:=io) (d:=d) (by omega)
  have atCall : reg (stage r (k+3)) 7 = Direct.virtualAt (io.byte d) := by
    rw [pushed.regs 7 (by decide),c.other 7 (by decide),a.other 7 (by decide),p.di,address (by omega)]
  have zero : (reg (stage r (k+3)) 6).setWidth 8 = 0 := by
    rw [pushed.regs 6 (by decide),c.other 6 (by decide),a.val]; rfl
  have count : reg (stage r (k+3)) 2 = num t := by
    rw [pushed.regs 2 (by decide),c.val,a.other 12 (by decide),p.cx12]
  have live : ∀ j < t, ((M r (k+3))[io.byte d + num j]?).isSome := by
    intro j hj
    rw [byteOff]
    exact area.move cap front _ (by omega)
  have clear : ∃ u v, SyscallResult r (k+3) u root 0x20344d (reg (stage r (k+3)) 4) v
      (fun x => StackPart (reg (stage r (k+3)) 4) x ∨ RangeMask (io.byte d) t x) ∧
      ∀ j < t, (M r u)[io.byte d+num j]? = some 0 := by
    unfold Direct.virtualAt at atCall
    rcases io.high with low|high
    · rw [ite_eq_left (by omega)] at atCall
      have a : Clearable (M r (k+3)) (io.byte d) t := ⟨by omega,by omega,live⟩
      obtain ⟨u,z,out⟩ := memset_zero o ent a positive atCall zero count (.inl (by omega))
      exact ⟨u,_,z,out⟩
    · rw [ite_eq_right (by omega)] at atCall
      have a : ElfExec.Clearable (M r (k+3)) (io.byte d) t := ⟨by omega,by omega,live⟩
      obtain ⟨u,z,out⟩ := ElfExec.zeroBSS o ent (map.keep (pushed.high.trans st.high))
        a positive atCall zero count
      exact ⟨u,_,z,out⟩
  obtain ⟨l,_,done,bytes⟩ := clear
  have jmp := jump8 o done.dest 0xb4 (by constructor; decide; decide; kernel_rfl) (by decide)
  have endflow : Flow r l (l+1) (BufferMask io sp d (d+t)) := .plain jmp.still
  refine ⟨l+1,jmp.dest,((front.allow fun _ hx => .inl hx).trans
    (done.flow.allow ?_)).trans endflow,?_,?_⟩
  · intro x hx
    rw [pushed.ptr] at hx
    unfold StackPart RangeMask at hx
    unfold BufferMask StackPart
    omega
  · intro j hj
    rw [jmp.regs]
    by_cases j4 : j = 4
    · rw [j4,done.rsp,pushed.ptr,BitVec.sub_add_cancel,p.ptr]
    have j6 : j ≠ 6 := by intro h6; rw [h6] at hj; exact (by decide : (6:BitVec 5) ∉ readSaved) hj
    have j2 : j ≠ 2 := by intro h2; rw [h2] at hj; exact (by decide : (2:BitVec 5) ∉ readSaved) hj
    rw [done.callee j (savedCallee j hj) j4,pushed.regs j j4,c.other j j2,a.other j j6]
  · intro j hj
    have x := bytes j hj
    rw [byteOff] at x
    rw [(Flow.plain (P := fun _ => False) jmp.still).frame _ (place (io:=io) (j:=d+j) (by omega)).protectedByte id]
    exact x

end
section
variable {io : Output}
variable {r : KernelRun} {k l n d t pos b : Nat} {root sp base : Word} {m : Ram}

def pageDst (io : Output) (d j : Nat) := io.byte (d+j)

private theorem blockPlus (m : Ram) (b u v : Nat) :
    blockAddr m b u + num v = blockAddr m b (u+v) := by
  rw [blockAddr,blockAddr,BitVec.add_assoc,num_add,Nat.add_assoc]

private theorem pageBatch (p : ReadPool m) (nz : b ≠ 0) (ok : b ≤ capacity m)
    (buf : Present m io n) (apart : DisjointPool m io n) (sub : d+t ≤ n) (cap : n ≤ 4096)
    (fit : pos%4096+t ≤ 4096) :
    ElfExec.Batch m (pageSrc m b pos) (pageDst io d) t := by
  have := io.low
  have := io.high
  have src (i : Nat) (hi : i < t) := p.pages b nz ok (pos%4096+i) (by omega)
  have addr (i : Nat) (hi : i < t) : (pageDst io d i).toNat = io.base.toNat+(d+i) :=
    byteLoc (io:=io) (by omega)
  refine ⟨⟨fun i hi => .inr ⟨(src i hi).1,(src i hi).2.1⟩,fun i hi => (src i hi).2.2,?_⟩,
    ⟨fun i hi => place (io := io) (by omega),fun i hi => buf (d+i) (by omega),?_⟩,?_,?_⟩
  · intro i hi
    have z := (src 0 (by omega)).1
    have l := (src i hi).1
    unfold Direct.virtualAt pageSrc
    rw [ite_eq_right (by intro lt; omega),ite_eq_right (by intro lt; omega),Nat.add_zero,
      BitVec.add_assoc,BitVec.add_comm Direct.directOffset,←BitVec.add_assoc,blockPlus]
  · intro i hi
    rw [pageDst,pageDst,Nat.add_zero,address (by omega),address (by omega),BitVec.add_assoc,num_add]
  · intro i hi j hj eq
    have miss := apart b nz ok (pos%4096+i) (by omega)
    change (pageSrc m b pos i).toNat < _ ∨ _ ≤ (pageSrc m b pos i).toNat at miss
    rw [eq,addr j hj] at miss
    omega
  · intro i hi j hj eq
    have a := addr i hi
    rw [eq,addr j hj] at a
    omega

private theorem readMap (f : Flow r k l (BufferMask io base 0 n)) (bd : base.toNat ≤ 0x1600000)
    (cap : n ≤ 4096) (map : Direct.Mapped r k root) : Direct.Mapped r l root := by
  have := io.low
  have := io.high
  apply f.mapped map
  intro x hit hx
  have low : 0x1a00000 ≤ x.toNat := hit.1
  have high : x.toNat < 0x21a00000 := hit.2
  unfold BufferMask StackPart at hx
  omega

private theorem bootLoad (f : Flow r k l (BufferMask io base 0 n)) (p : ReadPool (r.state k).cpu.external) :
    Backed (r.state l).cpu.external 0x20d000 8 := by
  refine ⟨p.boot.lo,p.boot.hi,fun j hj => f.live _ (.inl ?_) (p.boot.live j hj)⟩
  rw [Pipes.small_add (by change 0x20d000+j < 0x1600000; omega)]
  change 0x20d000+j < 0x1600000
  omega

private theorem decBlock (b : Nat) (nz : b ≠ 0) (small : b < 2^32) :
    ((num b).setWidth 32 - 1).setWidth 64 = num (b-1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,BitVec.toNat_sub,BitVec.toNat_setWidth,
    wordValue (by omega),wordValue (by omega),Nat.mod_eq_of_lt small]
  change ((2^32 - 1 + b) % 2^32) % 2^64 = b-1
  omega

private theorem addrShift (m : Ram) (b : Nat) (hi : 2^32 ≤ (blockAddr m b 0).toNat) :
    blockAddr m b 0 >>> 32 ≠ 0 := by
  intro eq
  have ne := congrArg BitVec.toNat eq
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow] at ne
  change _ = 0 at ne
  omega
end

section
variable {io : Output}
variable {r : KernelRun} {k l n d t pos b : Nat} {root sp base : Word} {m : Ram}

private theorem readSource (o : Ordinary r) (p : PagePrepared io r l root sp b pos d t)
    (f : Flow r k l (BufferMask io base 0 n)) (pages : ReadPool (r.state k).cpu.external)
    (nz : b ≠ 0) (ok : b ≤ capacity (r.state k).cpu.external) (small : b < 2^32) :
    Reached r (l+11) root 0x2033fe ∧ Still r l (l+11) ∧
    (∀ j, j ≠ 1 → j ≠ 2 → j ≠ 6 → reg (stage r (l+11)) j = reg (stage r l) j) ∧
    reg (stage r (l+11)) 6 = Direct.virtualAt (pageSrc (r.state k).cpu.external b pos 0) ∧
    reg (stage r (l+11)) 2 = num t := by
  have h := p.pc
  rw [ite_eq_right nz] at h
  obtain ⟨a,_⟩ := dec32Step o h 0xc9 rfl rfl (by constructor; decide; decide; kernel_rfl)
  have c := blockShift o a.dest
  have pre := f.trans (.plain (a.still.trans c.still))
  have e := poolBase o c.dest (bootLoad pre pages)
  let pa := blockAddr (r.state k).cpu.external b 0
  have addr : reg (stage r (l+3)) 1 = pa := by
    have ax : reg (stage r (l+1)) 1 = ((lo (stage r l) 1 - 1).setWidth 64) := a.val
    rw [e.val,c.val,ax,lo,p.cx,decBlock b nz small,numShl _ _ (by omega),
      pool,readLoad pre _ _ (by decide),BitVec.add_comm]
    unfold pa blockAddr pool
    rw [show 2^12 = (4096:Nat) by decide,Nat.add_zero]
  have g : Changed r (l+3) root 0x2033e0 2 (reg (stage r (l+3)) 1) :=
    mov64RRStep o e.dest 0x48 0xca (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have u : Changed r (l+4) root 0x2033e4 2 (reg (stage r (l+4)) 2 >>> 32) :=
    (Trap.shr64Imm8Step o g.dest 0x48 0xea 32 (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)).1
  have v := directBase o u.dest
  have w : Changed r (l+6) root 0x2033f1 6
      (reg (stage r (l+6)) 6 + reg (stage r (l+6)) 1) :=
    add64 o v.dest 0x48 0xce (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  obtain ⟨x,z,_⟩ := test64SelfStep o w.dest 0x48 0xd2 (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
  have flag : cc (stage r (l+8)) 4 = false := by
    change cc _ 4 = decide (reg (stage r (l+7)) 2 = 0) at z
    rw [z,w.other 2 (by decide),v.other 2 (by decide),u.val,g.val,addr]
    exact decide_eq_false (addrShift _ _ (pages.pages b nz ok 0 (by decide)).1)
  have y : Changed r (l+8) root 0x2033f8 6
      (if cc (stage r (l+8)) 4 then reg (stage r (l+8)) 1 else reg (stage r (l+8)) 6) :=
    cmov64 o x.dest 4 0x48 0xf1 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have a1 : Changed r (l+9) root 0x2033fb 6 (reg (stage r (l+9)) 6 + reg (stage r (l+9)) 0) :=
    add64 o y.dest 0x48 0xc6 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have a2 : Changed r (l+10) root 0x2033fe 2 (reg (stage r (l+10)) 12) :=
    mov64RRStep o a1.dest 0x4c 0xe2 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have keep (j : BitVec 5) (j1 : j ≠ 1) (j2 : j ≠ 2) (j6 : j ≠ 6) :
      reg (stage r (l+9)) j = reg (stage r l) j := by
    rw [y.other j j6,x.regs,w.other j j6,v.other j j6,u.other j j2,g.other j j2,
      e.other j j1,c.other j j1,a.other j j1]
  refine ⟨a2.dest,(((((((((a.still.trans c.still).trans e.still).trans g.still).trans u.still).trans
    v.still).trans w.still).trans x.still).trans y.still).trans a1.still).trans a2.still,?_,?_,?_⟩
  · intro j j1 j2 j6
    rw [a2.other j j2,a1.other j j6,keep j j1 j2 j6]
  · have hi := (pages.pages b nz ok (pos%4096) (by omega)).1
    rw [a2.other 6 (by decide),a1.val,keep 0 (by decide) (by decide) (by decide),p.ax,y.val,flag,
      ite_eq_right (by decide),x.regs,w.val,v.val,v.other 1 (by decide),u.other 1 (by decide),
      g.other 1 (by decide),addr,Direct.virtualAt,pageSrc,Nat.add_zero,
      ite_eq_right (by intro lt; omega),BitVec.add_assoc]
    unfold pa
    rw [blockPlus,Nat.zero_add,BitVec.add_comm]
  · rw [a2.val,a1.other 12 (by decide),keep 12 (by decide) (by decide) (by decide),p.cx12]
end

section
variable {io : Output}
variable {r : KernelRun} {k l n d t pos b : Nat} {root sp base : Word} {m : Ram}

private theorem read_allocated (o : Ordinary r) (p : PagePrepared io r l root sp b pos d t)
    (f : Flow r k l (BufferMask io base 0 n)) (pages : ReadPool (r.state k).cpu.external)
    (nz : b ≠ 0) (ok : b ≤ capacity (r.state k).cpu.external) (small : b < 2^32)
    (area : Present (M r k) io n) (apart : DisjointPool (M r k) io n) (positive : 0 < t)
    (le : d+t ≤ n) (cap : n ≤ 4096) (fit : pos%4096+t ≤ 4096)
    (bd : base.toNat ≤ 0x1600000) (map : Direct.Mapped r k root) :
    ∃ u, PageResult io r l u root sp d t
      (fun j => physical (r.state k).cpu.external b (pos%4096+j)) := by
  have := io.low
  have := io.high
  obtain ⟨pc,st,keep,si,dx⟩ := readSource o p f pages nz ok small
  have pre := f.trans (.plain st)
  have batch := pageBatch (io:=io) pages nz ok area apart le cap fit
  have di : reg (stage r (l+11)) 7 = Direct.virtualAt (pageDst io d 0) := by
    rw [keep 7 (by decide) (by decide) (by decide),p.di,pageDst,Nat.add_zero,
      address (by omega)]
  obtain ⟨back,ptr,kept,moved⟩ := copyPageWide (wr:=false) o pc (readMap pre bd cap map)
    (flowSpace (.plain (P:=fun _ => False) st) p.room)
    ((keep 4 (by decide) (by decide) (by decide)).trans p.ptr) (batch.grow pre)
    di si dx positive (by omega)
  refine ⟨_,back,(Flow.plain st).trans (moved.flow.allow ?_),?_,?_⟩
  · intro x hx
    rcases hx with stack|⟨j,hj,rfl⟩
    · exact .inl stack
    · right
      rw [pageDst,byteLoc (io:=io) (by omega)]
      omega
  · intro j hj
    by_cases j4 : j = 4
    · rw [j4,ptr,p.ptr]
    have free : j ∉ Direct.copyClobbers ∧ j ≠ 1 ∧ j ≠ 2 ∧ j ≠ 6 := by
      simp [readSaved,readRegs] at hj
      rcases hj with h|h|h|h|h|h|h <;> rw [h] at j4 ⊢ <;> first | decide | exact False.elim (j4 rfl)
    exact (kept j free.1).trans (keep j free.2.1 free.2.2.1 free.2.2.2)
  · intro j hj
    have src := pages.pages b nz ok (pos%4096+j) (by omega)
    have hi : 2^32 ≤ (pageSrc (r.state k).cpu.external b pos j).toNat := src.1
    have miss := apart b nz ok (pos%4096+j) (by omega)
    change (pageSrc (r.state k).cpu.external b pos j).toNat < _ ∨ _ ≤ (pageSrc (r.state k).cpu.external b pos j).toNat at miss
    have eq := pre.frame _ (.inr (.inr hi)) (by unfold BufferMask StackPart; omega)
    refine (moved.copied j hj).trans (eq.trans ?_)
    unfold Ramfs.physical ramReadByte
    have present := src.2.2
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp present
    rw [pageSrc,hv]
    exact congrArg some (congrArg (fun x : Option UInt8 => x.getD 0) hv).symm

end
section
variable {io : Output}
variable {r : KernelRun} {k l u n d t off : Nat} {root sp base : Word} {i : Slot}

structure ReadEnvironment (io : Output) (r : KernelRun) (k : Nat) (root : Word) (i : Slot) (off n : Nat) : Prop where
  live : Resident (r.state k).cpu.external
  map : Direct.Mapped r k root
  pages : ReadPool (r.state k).cpu.external
  inv : RamfsInvariants (r.state k).cpu.external
  area : Present (M r k) io n
  apart : DisjointPool (M r k) io n
  cap : n ≤ 4096
  endPos : off+n ≤ fileSize (r.state k).cpu.external i

structure ReadBoundary (io : Output) (r : KernelRun) (l : Nat) (root sp : Word) (i : Slot) (off n d : Nat) : Prop where
  more : d < n → ReadCursor r l root sp io.addr i off n d
  stop : d = n → Reached r l root 0x203451
  count : reg (stage r l) 3 = num n
  ptr : reg (stage r l) 4 = sp

private theorem readAdvance {data : Nat → UInt8} {b : Nat}
    (o : Ordinary r) (s : ReadCursor r l root sp io.addr i off n d)
    (p : PagePrepared io r (l+15) root sp b (off+d) d t) (st : Still r l (l+15))
    (keep : ∀ j, j ∈ readRegs → reg (stage r (l+15)) j = reg (stage r l) j)
    (pg : PageResult io r (l+15) u root sp d t data) (le : d+t ≤ n) (cap : n ≤ 4096) :
    ReadBoundary io r (u+3) root sp i off n (d+t) ∧
    Flow r l (u+3) (BufferMask io sp d (d+t)) ∧
    ∀ j < t, (r.state (u+3)).cpu.external[io.byte (d+j)]? = some (data j) := by
  have := io.low
  have := io.high
  have a : Changed r u root 0x203406 14 (reg (stage r u) 14 + reg (stage r u) 12) :=
    add64 o pg.pc 0x4d 0xe6 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have saved (j : BitVec 5) (hj : j ∈ readRegs) : reg (stage r u) j = reg (stage r l) j :=
    (pg.keep j (List.mem_cons_of_mem 12 hj)).trans (keep j hj)
  have next : reg (stage r (u+1)) 14 = num (d+t) := by
    rw [a.val,saved 14 (by decide),s.done,pg.keep 12 (by decide),p.cx12,num_add]
  obtain ⟨v,cf⟩ := cmp64RRStep o a.dest 0x49 0xde (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have flag : cc (stage r (u+2)) 3 = !(decide (d+t < n)) := by
    rw [cc,cf,condHolds_3]
    change (!decide ((reg (stage r (u+1)) 14).toNat < (reg (stage r (u+1)) 3).toNat)) = _
    rw [next,a.other 3 (by decide),saved 3 (by decide),s.count,wordValue (by omega),wordValue (by omega)]
  have br := cond8 o v.dest 3 0x46 _ flag (by constructor; decide; decide; kernel_rfl) (by decide)
  have still := (a.still.trans v.still).trans br.still
  have flow := ((Flow.plain st).trans pg.flow).trans (.plain still)
  have kept (j : BitVec 5) (hj : j ∈ readRegs) (ne : j ≠ 14) :
      reg (stage r (u+3)) j = reg (stage r l) j := by
    rw [br.regs,v.regs,a.other j ne,saved j hj]
  have count := (kept 3 (by decide) (by decide)).trans s.count
  have ptr := (kept 4 (by decide) (by decide)).trans s.ptr
  refine ⟨⟨?_,?_,count,ptr⟩,flow,?_⟩
  · intro gt
    rw [decide_eq_true gt] at br
    refine ⟨br.dest,ptr,?_,flowContains flow s.args ?_,flowSpace flow s.room,
      (kept 13 (by decide) (by decide)).trans s.stride,count,
      (kept 15 (by decide) (by decide)).trans s.offset,?_⟩
    · rw [kept 5 (by decide) (by decide),s.bp]
    · intro j hj hx
      have := s.args.lo
      have := s.args.hi
      have := Pipes.small_add (a:=sp) (i:=j) (by omega)
      unfold BufferMask StackPart at hx
      omega
    · rw [br.regs,v.regs,next]
  · intro eq
    rw [decide_eq_false (by omega : ¬ d+t<n)] at br
    exact br.dest
  · intro j hj
    exact ((Flow.plain (P:=fun _ => False) still).frame _
      (place (io:=io) (j:=d+j) (by omega)).protectedByte id).trans (pg.bytes j hj)

private theorem read_iteration (o : Ordinary r) (s : ReadCursor r l root sp io.addr i off n d)
    (env : ReadEnvironment io r k root i off n) (lt : d < n)
    (f : Flow r k l (BufferMask io base 0 n)) (bd : base.toNat ≤ 0x1600000) :
    let t := chunk (off+d) (n-d)
    ∃ u, ReadBoundary io r u root sp i off n (d+t) ∧ Flow r l u (BufferMask io sp d (d+t)) ∧
      ∀ j < t, (r.state u).cpu.external[io.byte (d+j)]? =
        some (pageData (r.state k).cpu.external i (off+d) j) := by
  have bound := Nat.le_trans env.endPos (env.inv.size i)
  obtain ⟨p,st,keep⟩ := read_prepare o s lt bound f env.live
  have front := f.trans (.plain st)
  obtain ⟨pos,sub,fit⟩ := chunk_bounds (off+d) (n:=n-d) (by omega)
  let b := blockNo (r.state k).cpu.external i ((off+d)/4096)
  have doPage : ∃ u, PageResult io r (l+15) u root sp d (chunk (off+d) (n-d))
      (pageData (r.state k).cpu.external i (off+d)) := by
    by_cases nz : b = 0
    · have eq : pageData (r.state k).cpu.external i (off+d) = fun _ => 0 := by
        funext j; exact ite_eq_left nz
      rw [eq]
      unfold b at nz
      rw [nz] at p
      exact read_hole o p (readMap front bd env.cap env.map) (env.area.move env.cap front) pos (by omega) env.cap
    · have own : owns (r.state k).cpu.external i ((off+d)/4096) b := ⟨by omega,nz,rfl⟩
      have eq : pageData (r.state k).cpu.external i (off+d) =
          fun j => physical (r.state k).cpu.external b ((off+d)%4096+j) := by
        funext j; exact ite_eq_right nz
      rw [eq]
      exact read_allocated o p front env.pages nz (env.inv.valid own).2.2.2
        (BitVec.isLt _) env.area env.apart pos (by omega) env.cap fit bd env.map
  obtain ⟨u,pg⟩ := doPage
  exact ⟨_,readAdvance o s p st keep pg (by omega) env.cap⟩

end

section
variable {io : Output}
variable {r : KernelRun} {k l u n d t off : Nat} {root sp base : Word} {i : Slot}

private theorem readBody (o : Ordinary r) (env : ReadEnvironment io r k root i off n)
    (bd : base.toNat ≤ 0x1600000) (le : sp.toNat ≤ base.toNat)
    (budget : Nat) (fuel : n ≤ d+budget)
    (s : ReadCursor r l root sp io.addr i off n d) (lt : d < n)
    (f : Flow r k l (BufferMask io base 0 n)) :
    ∃ u, ReadBoundary io r u root sp i off n n ∧ Flow r l u (BufferMask io sp d n) ∧
      ReadPages (r.state k).cpu.external (r.state u).cpu.external i io.byte off d (n-d) := by
  have := io.low
  have := io.high
  induction budget generalizing l d with
  | zero => omega
  | succ budget ih =>
    obtain ⟨v,next,step,bytes⟩ := read_iteration o s env lt f bd
    let t := chunk (off+d) (n-d)
    have bounds : 0 < t ∧ t ≤ n-d := by
      have h := chunk_bounds (off+d) (n:=n-d) (by omega)
      exact ⟨h.1,h.2.1⟩
    have rest : ∃ u, ReadBoundary io r u root sp i off n n ∧ Flow r v u (BufferMask io sp (d+t) n) ∧
        ReadPages (r.state k).cpu.external (r.state u).cpu.external i io.byte off (d+t) (n-(d+t)) := by
      by_cases more : d+t < n
      · exact ih (by omega) (next.more more) more (f.trans (step.allow (by
          intro x hx
          change BufferMask io sp d (d+t) x at hx
          unfold BufferMask StackPart at hx ⊢
          omega)))
      · have eq : d+t = n := by omega
        change ReadBoundary io r v root sp i off n (d+t) at next
        rw [eq] at next
        rw [eq,Nat.sub_self]
        exact ⟨v,next,.refl,.stop n⟩
    obtain ⟨u,stop,tail,read⟩ := rest
    refine ⟨u,stop,(step.allow ?_).trans (tail.allow ?_),.more d (n-d) (by omega) ?_ ?_⟩
    · intro x hx
      change BufferMask io sp d (d+t) x at hx
      unfold BufferMask StackPart at hx ⊢
      omega
    · intro x hx
      unfold BufferMask StackPart at hx ⊢
      omega
    · intro j hj
      change j < t at hj
      have := env.cap
      have loc := byteLoc (io:=io) (d:=d+j) (by omega)
      exact (tail.frame _ (place (io:=io) (j:=d+j) (by omega)).protectedByte (by unfold BufferMask StackPart; omega)).trans (bytes j hj)
    · rw [Nat.sub_sub]
      exact read

private theorem pages_still (pages : ReadPages (r.state k).cpu.external (r.state l).cpu.external
    i io.byte off d n) (bound : d+n ≤ 4096) (st : Still r l u) :
    ReadPages (r.state k).cpu.external (r.state u).cpu.external i io.byte off d n := by
  have := io.low
  have := io.high
  induction pages with
  | stop d => exact .stop d
  | more d n h bytes rest ih =>
    have := (chunk_bounds (off+d) h).2.1
    refine .more d n h ?_ (ih (by omega))
    intro j hj
    exact ((Flow.plain (P:=fun _ => False) st).frame _
      (place (io:=io) (j:=d+j) (by omega)).protectedByte id).trans (bytes j hj)
end

section
variable {io : Output}
variable {r : KernelRun} {k l n : Nat} {root ret off len : Word} {i : Slot}

private theorem rdStart (o : Ordinary r) (s : ReadLoopStart r k root ret off len i)
    (space : Space (r.state k).cpu.external (reg (stage r k) 4) 9)
    (dx : reg (stage r k) 2 = io.addr) :
    let n := readLen (r.state k).cpu.external i off.toNat len.toNat
    ReadCursor r (k+22) root (reg (stage r (k+7)) 4-8) io.addr i off.toNat n 0 ∧
    Flow r (k+7) (k+22) (StackPart (reg (stage r (k+7)) 4)) := by
  have a : Changed r (k+19) root 0x2033c1 15 (reg (stage r (k+19)) 6) :=
    mov64RRStep o s.dest 0x49 0xf7 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have b : Changed r (k+20) root 0x2033c4 14 0 :=
    xor32SelfRexStep o a.dest 0x45 0xf6 (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
  have c := jump8 o b.dest 0x45 (by constructor; decide; decide; kernel_rfl) (by decide)
  have st := (a.still.trans b.still).trans c.still
  have f := s.flow.trans (.plain st)
  have keep (j : BitVec 5) (j14 : j ≠ 14) (j15 : j ≠ 15) :
      reg (stage r (k+22)) j = reg (stage r (k+19)) j := by
    rw [c.regs,b.other j j14,a.other j j15]
  have cell := s.saved.stack.free.fst
  refine ⟨⟨c.dest,(keep 4 (by decide) (by decide)).trans s.ptr,?_,⟨f.cell cell,?_⟩,?_,
    (keep 13 (by decide) (by decide)).trans s.stride,(keep 3 (by decide) (by decide)).trans s.count,
    ?_,(c.regs 14).trans b.val⟩,f⟩
  · rw [keep 5 (by decide) (by decide),s.bp,s.saved.pos]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (reg (stage r k) 4 + ·) (by decide)
  · rw [stillMemLoadEq st _ _ cell.hi,s.destWord,dx]
  · have room := (flowSpace f (flowSpace s.saved.flow space)).rest.rest.rest.rest.rest.rest.rest
    rw [s.saved.pos]
    have eq : reg (stage r k) 4-48-8 = reg (stage r k) 4-8-8-8-8-8-8-8 := by
      simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
      exact congrArg (reg (stage r k) 4 + ·) (by decide)
    rw [eq]; exact room
  · rw [c.regs,b.other 15 (by decide),a.val,s.offset,num,BitVec.ofNat_toNat,BitVec.setWidth_eq]

private theorem rdReturn (o : Ordinary r) (s : Saved r k root ret .rd 1) (low : ret.toNat < 2^32)
    (cap : n ≤ 4096)
    (stop : ReadBoundary io r l root (reg (stage r (k+7)) 4-8) i off.toNat n n)
    (flow : Flow r (k+7) l (BufferMask io (reg (stage r (k+7)) 4) 0 n)) :
    SyscallResult r k (l+9) root ret (reg (stage r k) 4) (num n)
      (BufferMask io (reg (stage r k) 4) 0 n) ∧ Still r l (l+9) := by
  have := io.low
  have := io.high
  have a : Changed r l root 0x203454 0 (reg (stage r l) 3) :=
    mov64RRStep o (stop.stop rfl) 0x48 0xd8 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have b : Changed r (l+1) root 0x203458 4 (reg (stage r (l+1)) 4 + 8) :=
    add64Imm8Step o a.dest 0x48 0xc4 8 (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
  have ptr : reg (stage r (l+2)) 4 = reg (stage r (k+7)) 4 := by
    rw [b.val,a.other 4 (by decide),stop.ptr,BitVec.sub_add_cancel]
  have st := a.still.trans b.still
  have body := flow.trans (.plain st)
  have above : Pipes.Above (r.state (l+2)).cpu.external (r.state (k+7)).cpu.external
      (reg (stage r (k+7)) 4) := by
    intro x lo hi
    have := s.stack.words.first.lo
    exact body.frame x (.inl hi) (by unfold BufferMask StackPart; omega)
  have done := restoreFrame .rd o b.dest (ptr.trans s.pos)
    (s.stack.words.survive ⟨above,ptr⟩) low
  have tail := st.trans done.steps
  refine ⟨⟨done.dest,done.ptr,done.answer.trans ((b.other 0 (by decide)).trans
    (a.val.trans stop.count)),done.saved,?_⟩,tail⟩
  refine (s.flow.allow fun _ hx => .inl hx).trans ((flow.allow ?_).trans (.plain tail))
  intro x hx
  have := s.bound
  unfold BufferMask StackPart at hx ⊢
  omega
end

section
variable {io : Output}
variable {r : KernelRun} {k l n : Nat} {root ret off len : Word} {i : Slot}

private theorem readToOutput (o : Ordinary r) (h : Entering r k root 0x203380 ret 7)
    (space : Space (r.state k).cpu.external (reg (stage r k) 4) 9)
    (live : Resident (r.state k).cpu.external) (map : Direct.Mapped r k root)
    (poolOk : ReadPool (r.state k).cpu.external) (inv : RamfsInvariants (r.state k).cpu.external)
    (arg : lo (stage r k) 7 = BitVec.ofNat 32 i.val) (si : reg (stage r k) 6 = off)
    (dx : reg (stage r k) 2 = io.addr) (cx : reg (stage r k) 1 = len)
    (requested : len.toNat ≤ 4096)
    (area : Present (M r k) io (readLen (M r k) i off.toNat len.toNat))
    (apart : DisjointPool (M r k) io (readLen (M r k) i off.toNat len.toNat)) :
    let n := readLen (r.state k).cpu.external i off.toNat len.toNat
    ∃ t, SyscallResult r k t root ret (reg (stage r k) 4) (num n)
        (BufferMask io (reg (stage r k) 4) 0 n) ∧
      ReadPages (r.state k).cpu.external (r.state t).cpu.external i io.byte off.toNat 0 n := by
  let n := readLen (r.state k).cpu.external i off.toNat len.toNat
  have start := ramfs_read_kernel_start o h live arg si cx
  dsimp only
  split at start
  · rename_i zero
    obtain ⟨t,z⟩ := start
    rw [zero]
    exact ⟨t,⟨z.dest,z.rsp,z.rax,z.callee,z.flow.allow (fun _ hx => .inl hx)⟩,.stop 0⟩
  rename_i nz
  have positive : 0 < n := Nat.pos_of_ne_zero nz
  have bound : off.toNat + n ≤ fileSize (r.state k).cpu.external i := by
    unfold n readLen at positive ⊢
    omega
  have cap : n ≤ 4096 := Nat.le_trans (Nat.min_le_left _ _) requested
  have env : ReadEnvironment io r k root i off.toNat n := ⟨live,map,poolOk,inv,area,apart,cap,bound⟩
  obtain ⟨s,f⟩ := rdStart (io:=io) o start space dx
  have bd := h.stack.words.first.hi
  have top := start.saved.bound
  have addr := sub8Bound start.saved.stack.free.fst
  have pre : Flow r k (k+22) (BufferMask io (reg (stage r k) 4) 0 n) :=
    (start.saved.flow.allow (fun _ hx => .inl hx)).trans
      (f.allow (fun _ hx => .inl ⟨hx.1,Nat.lt_of_lt_of_le hx.2 top⟩))
  obtain ⟨u,stop,body,pages⟩ := readBody o env (base:=reg (stage r k) 4)
    (by omega) (by omega) n (by omega) s positive pre
  have full : Flow r (k+7) u (BufferMask io (reg (stage r (k+7)) 4) 0 n) :=
    (f.allow (fun _ hx => .inl hx)).trans (body.allow (by
      intro x hx
      unfold BufferMask StackPart at hx ⊢
      omega))
  obtain ⟨result,tail⟩ := rdReturn (off:=off) o start.saved h.low cap stop full
  rw [Nat.sub_zero] at pages
  exact ⟨_,result,pages_still (io:=io) pages (by rw [Nat.zero_add]; exact cap) tail⟩

end
end ReadTargets

private theorem virtualInjective {x y : Word} (a : ElfExec.Place x) (b : ElfExec.Place y)
    (eq : Direct.virtualAt x = Direct.virtualAt y) : x = y := by
  have hx := a.bounds.2
  have hy := b.bounds.2
  have vx : (x + Direct.directOffset).toNat = x.toNat + 0xffff800000000000 :=
    BitVec.toNat_add_of_lt (by change x.toNat + 0xffff800000000000 < 2^64; omega)
  have vy : (y + Direct.directOffset).toNat = y.toNat + 0xffff800000000000 :=
    BitVec.toNat_add_of_lt (by change y.toNat + 0xffff800000000000 < 2^64; omega)
  have same := congrArg BitVec.toNat eq
  unfold Direct.virtualAt at same
  apply BitVec.eq_of_toNat_eq
  split at same <;> split at same <;> omega

structure ReadAccess (r : KernelRun) (root : Word) (depth : Nat) (file : FileData) : Prop where
  deep : 9 ≤ depth
  inputs : ∀ {k ret sp inode off} {dst : Nat → Word} {n : Nat},
    AtCall r k root 0x203380 ret sp inode off (Direct.virtualAt (dst 0)) (num n) →
    ret.toNat < 2^32 → Space (M r k) sp depth →
    0 < n → n ≤ 4096 → ElfExec.Range (M r k) dst n →
    (∀ j < n, ∀ b < n, dst j = dst b → j = b) →
    Ramfs.Resident (M r k) ∧
    ∃ i : Fin 256, lo (stage r k) 7 = BitVec.ofNat 32 i.val ∧
      (off.toNat < Ramfs.fileSize (M r k) i →
        Direct.Mapped r k root ∧ Ramfs.ReadPool (M r k) ∧ Ramfs.RamfsInvariants (M r k) ∧
        ∃ io : ReadTargets.Output, io.base = dst 0 ∧
        ReadTargets.DisjointPool (M r k) io (Ramfs.readLen (M r k) i off.toNat n) ∧
        ∀ j < n, off.toNat+j < Ramfs.fileSize (M r k) i →
          file inode (off.toNat+j) = some (Ramfs.ramfsByte (M r k) i (off.toNat+j)))

theorem ramfsReadCb {file : FileData} (o : Ordinary r) (a : ReadAccess r root depth file) :
    ElfExec.RamfsReadCb r root depth file := by
  constructor
  intro k ret sp inode off dst n call low room pos cap range inj
  obtain ⟨live,i,arg,data⟩ :=
    a.inputs (dst := dst) (n := n) call low room pos cap range inj
  have nn : (num n).toNat = n := Transfer.wordNat (by omega)
  have space : Space (M r k) (reg (stage r k) 4) 9 := by rw [call.ptr]; exact room.limit a.deep
  have e : Entering r k root 0x203380 ret 7 :=
    ⟨call.dest,Stack.start (space.limit (by decide)) (by rw [call.ptr]; exact ⟨call.cell,call.top⟩),low⟩
  by_cases eof : Ramfs.fileSize (M r k) i ≤ off.toNat
  · obtain ⟨l,z⟩ := Ramfs.ramfs_read_kernel_eof o e live arg call.toPtr eof
    rw [call.ptr] at z
    refine ⟨l,0,⟨z.dest,z.rsp,z.rax,z.callee,z.flow.allow (fun _ => Or.inl)⟩,?_⟩
    intro eq
    have eq' := congrArg BitVec.toNat eq
    rw [nn] at eq'
    change 0 = n at eq'
    omega
  obtain ⟨map,pool,inv,io,base,apart,bytes⟩ := data (by omega)
  have eq : ∀ j < n, dst j = io.byte j := by
    intro j hj
    have small : j < 4096 := by omega
    apply virtualInjective (range.place j hj) (ReadTargets.place small)
    rw [←range.linear j hj,ReadTargets.address small,ReadTargets.Output.addr,base]
  have area : ReadTargets.Present (M r k) io (Ramfs.readLen (M r k) i off.toNat n) := by
    have le : Ramfs.readLen (M r k) i off.toNat n ≤ n := Nat.min_le_left _ _
    intro j hj
    have z := range.present j (by omega)
    rw [eq j (by omega)] at z
    exact z
  obtain ⟨l,z,pages⟩ := ReadTargets.readToOutput (io := io) o e space live map pool inv arg
    call.toPtr (by rw [ReadTargets.Output.addr,base]; exact call.fromPtr) call.count
    (by rw [nn]; exact cap) (by rw [nn]; exact area) (by rw [nn]; exact apart)
  rw [nn,call.ptr] at z
  rw [nn] at pages
  let count := Ramfs.readLen (M r k) i off.toNat n
  have le : count ≤ n := Nat.min_le_left _ _
  refine ⟨l,num count,⟨z.dest,z.rsp,z.rax,z.callee,z.flow.allow ?_⟩,?_⟩
  · rintro x (st|⟨lo,hi⟩)
    · exact .inl st
    change x.toNat < io.base.toNat + count at hi
    let j := x.toNat - io.base.toNat
    have lt : j < n := by unfold j; omega
    refine .inr ⟨j,lt,?_⟩
    rw [eq j lt]
    apply BitVec.eq_of_toNat_eq
    rw [ReadTargets.byteLoc (by omega)]
    unfold j; omega
  · intro full j hj
    have size : count = n := by
      have val := congrArg BitVec.toNat full
      rw [nn,Transfer.wordNat (by omega)] at val
      exact val
    have h : j < count := by omega
    have len : count ≤ Ramfs.fileSize (M r k) i - off.toNat := Nat.min_le_right _ _
    rw [bytes j hj (by omega),eq j hj]
    simpa only [Nat.zero_add] using pages.byte j h

structure UnmapAccess (r : KernelRun) (root : Word) : Prop where
  hardware : Sched.Hardware r
  valid : Sched.IsRoot root
  bank : ∀ {k sp ret s}, Reached r k root 0x205620 → R r k 4 = sp →
    Contains (M r k) sp ret → Space (M r k) sp 1 → ret.toNat < 2^32 →
    R r k 7 = Roles.procAddr s → UnmapBank r k s ∧ LiveTables (M r k) ∧
    D r k (slotEntry s) 64 = c6iMetalLayout.slotPml4 s ∧ D r k (UserRoot s) 64 = c6iMetalLayout.slotPml4 s

theorem unmapAllCb (o : Ordinary r) (a : UnmapAccess r root) : ElfExec.UnmapAllCb r root := by
  constructor
  intro k sp ret s h ptr top room low di
  obtain ⟨bank,live,entry,cr3⟩ := a.bank h ptr top room low di
  obtain ⟨l,u⟩ := user_unmap_all o a.hardware h ptr top room low di bank a.valid live entry cr3
  have f := u.back.flow
  have sub (x : Word) (hit : UnmapWrites sp s x) :
      Sched.localStack sp x.toNat ∨ ElfExec.pageChanges s x.toNat := by
    rcases hit with st|leaf|cnt
    · exact .inl st
    · exact .inr (.inl leaf)
    · right; right
      have loc := Sched.fieldNat s (j := 760) (by decide)
      change (Sched.field s 760).toNat ≤ x.toNat ∧ x.toNat < (Sched.field s 760).toNat + 8 at cnt
      unfold ElfExec.procBytes
      omega
  exact ⟨l,⟨u.back.dest,u.back.rsp,u.back.callee,⟨f.order,f.quiet,
    fun j lo hi x hx miss => f.tick j lo hi x hx (mt (sub x) miss),
    fun x hx miss => f.frame x hx (mt (sub x) miss),f.controls⟩⟩,u.count,u.clear⟩

section Mapping
open VmClock

def PageBank (r : KernelRun) (k : Nat) (_sp : Word) := Sched.Bank r k

def PageAccess (r : KernelRun) (root : Word) :=
  ∀ {k sp ret va s}, Reached r k root 0x2053e0 → R r k 4 = sp → Contains (M r k) sp ret →
    Space (M r k) sp 7 → ret.toNat < 2^32 → R r k 7 = Roles.procAddr s →
    R r k 6 = va → ElfExec.pageVA va →
    PageBank r k sp ∧ MapData r k root s (unmapIndex va) ∧
    (¬ absent (M r k) s (unmapIndex va) → ElfExec.mappedPage (M r k) s va)

private theorem stackLow {m : Ram} (top : Cell m sp) (space : Space m sp depth) :
    0x1200000 + 8 * depth ≤ sp.toNat := by
  induction depth generalizing sp with
  | zero => exact top.lo
  | succ n ih =>
    have h := ih space.fst space.rest
    rw [sub_word_toNat (by have := top.lo; change 8 ≤ sp.toNat; omega)] at h
    change 0x1200000 + 8*n ≤ sp.toNat - 8 at h
    omega

theorem PageBank.entry (bank : PageBank r k sp) (top : Cell (M r k) sp)
    (room : Space (M r k) sp 7) : Sched.Bank r k ∧ Sched.Room sp 56 :=
  ⟨bank,stackLow top room,top.hi⟩

theorem userMapPageCb (o : Ordinary r) (a : PageAccess r root) : ElfExec.UserMapPageCb r root := by
  constructor
  intro k sp ret va s h ptr top room low di si page
  obtain ⟨bank,data,existing⟩ := a h ptr top room low di si page
  have ok : accepts va := (accepts_iff _).mpr ⟨page.1.1,by have := page.1.2; omega,page.2⟩
  obtain ⟨bank,free⟩ := PageBank.entry bank top.toCell room
  obtain ⟨l,z,eff,keep⟩ := Low.user_map_page_valid o ⟨h,bank⟩ ptr top free low di
    (si.trans (acceptsIndex ok).1) data
  let i := unmapIndex va
  have phys : c6iMetalLayout.slotBase s + num (va.toNat - 2^32) = physAt s i := by
    have eq : va.toNat - 2^32 = i*4096 := by
      have := page.2
      have := page.1.1
      unfold i unmapIndex
      omega
    exact congrArg (fun n => c6iMetalLayout.slotBase s + num n) eq
  have pte : Transfer.ptBase s + num (8*((va.toNat-2^32)/4096)) = pteAt s i := by
    exact congrArg (fun n => Transfer.ptBase s + num n) (Nat.mul_comm 8 i)
  refine ⟨l,⟨z.atEnd.dest,z.rsp,keep,z.trail.widen ?_⟩,?_⟩
  · intro y hit
    unfold ElfExec.mapChanges
    rw [phys,pte]
    rcases hit with st|pg|entry|cnt
    · exact .inl st
    · exact .inr (.inr (.inr pg))
    · exact .inr (.inr (.inl entry))
    · have := Sched.fieldNat s (j := 760) (by decide)
      unfold Sched.area at cnt
      right; left
      unfold ElfExec.procBytes
      omega
  · intro _
    unfold ElfExec.mappedPage
    rw [phys,pte]
    unfold mapEffect at eff
    by_cases miss : absent (M r k) s (unmapIndex va)
    · rw [ite_eq_left miss] at eff
      exact eff.entry
    rw [ite_eq_right miss] at eff
    have prev := existing miss
    unfold ElfExec.mappedPage at prev
    rw [phys,pte] at prev
    refine Eq.trans (memLoad_eq_of_bytes _ _ _ _ ?_) prev
    intro j hj
    have remote := (leafAddress s (Nat.lt_trans data.lt (by decide)) (pteAt s i) rfl).2 j hj
    apply eff.byte _ (.inr remote)
    have := (pteNat s data.lt).2.1
    change ¬Sched.localStack sp (pteAt s (unmapIndex va) + num j).toNat
    rw [show (pteAt s (unmapIndex va) + num j).toNat = _ from data.rd.addr hj]
    have := top.hi
    unfold Sched.localStack
    omega
end Mapping

theorem bootRolesReset {file : FileData} (o : Ordinary r) (a : BootReset.Site r k root s)
    (unmap : UnmapAccess r root) (read : ReadAccess r root depth file) (maps : PageAccess r root)
    (frame : BootReset.Frame r (k+4) root s)
    (g : ElfExec.CommitAccess (ElfExec.commitFrame r (k+4) root s) depth file) :
    ∃ l, BootReset.Result r k l root s :=
  BootReset.run o a (unmapAllCb o unmap) (ramfsReadCb o read) (userMapPageCb o maps) frame g

structure ExecServices (r : KernelRun) (root : Word) (depth : Nat) : Prop where
  deep : 15 ≤ depth
  links : ValidRamfsLinks r root
  path : ExecPathAccess r root depth
  abort : ExitAccess r root
  validate : ∀ {k sp s}, Reached r k root 0x201bde → R r k 4 = execSP sp → R r k 5 = sp-8 →
    R r k 3 = Roles.procAddr s → Space (M r k) (execSP sp) (depth+5) →
    ∃ j n file, Flow r k j (ExecScratch (execBase sp)) ∧
      Entering r j root 0x205f00 0x201c12 6 ∧
      R r j 4 + 8 = execSP sp ∧ R r j 5 = sp-8 ∧ R r j 3 = Roles.procAddr s ∧
      ReadAccess r root n file ∧ ElfExec.InfoFree (R r j 4) (R r j 6) ∧
      ElfExec.ValidateAccess (ElfExec.validateFrame r j root) n file
  frame : ∀ {j l sp}, Entering r j root 0x205f00 0x201c12 6 →
    R r j 4 + 8 = execSP sp → R r j 5 = sp-8 → ElfExec.Validated r j l root 0x201c12 →
    TrailSupport r j l ∧ StableOutside r j l
      (fun x => ElfExec.validateChanges (R r j 4) (R r j 6) x.toNat) (ExecScratch (execBase sp))
  unmap : UnmapAccess r root
  commit : ∀ {k s bp}, Entering r k root 0x2016d0 0x201c36 11 →
    R r k 7 = Roles.procAddr s → R r k 6 = bp + (0xb0#8).signExtend 64 →
    R r k 2 = bp + (0x98#8).signExtend 64 →
    ElfExec.afterUnmap (M r k) root s = root ∧
    ∃ n file, ReadAccess r root n file ∧ PageAccess r root ∧ ResetAccess r root ∧
      ElfExec.CommitAccess (ElfExec.commitFrame r k root s) n file
  support : ∀ {k l s}, ElfExec.Committed r k l root 0x201c36 s → TrailSupport r k l

structure ExecInputs (r : KernelRun) (root : Word) (depth : Nat) : Prop
    extends ExecServices r root depth where
  vectors : ExecVecInputs r root (depth+5)

private theorem execServices (o : Ordinary r) (a : ExecServices r root depth) :
    Unified.ValidateAccess r root (depth+5) ∧ Unified.CommitAccess r root := by
  refine ⟨⟨?_,a.frame⟩,⟨unmapAllCb o a.unmap,?_,a.support⟩⟩
  · intro k sp s h ptr bp bx room
    obtain ⟨j,n,file,fl,e,p,b,c,read,free,g⟩ := a.validate h ptr bp bx room
    exact ⟨j,n,file,fl,e,p,b,c,ramfsReadCb o read,free,g⟩
  · intro k s bp h di si dx
    obtain ⟨eq,n,file,read,page,reset,g⟩ := a.commit h di si dx
    refine ⟨eq,n,file,?_,?_,?_,g⟩
    · rw [eq]; exact ramfsReadCb o read
    · rw [eq]; exact userMapPageCb o page
    · rw [eq]; exact procResetCb o reset

theorem execAccess (o : Ordinary r) (a : ExecInputs r root depth) : ExecAccess r root depth := by
  obtain ⟨check,install⟩ := execServices o a.toExecServices
  exact ⟨a.deep,a.links,resolveExecCb o a.path,a.vectors,check,install,a.abort⟩

def WiredFromMemory (r : KernelRun) : Prop :=
  ∀ {root depth}, ExecServices r root depth → ∀ {k sp ret s},
    Reached r k root 0x201980 → R r k 4 = sp → Contains (M r k) sp ret →
    Space (M r k) sp (depth+20) → ret.toNat < 2^32 → R r k 7 = Roles.procAddr s →
    ExecFacts (M r k) s → ExecVec.UserVectors r k root s →
    ∃ l v, SyscallResult r k l root ret sp v (ExecWrites sp) ∧
      ExecOutcome (M r k) (M r l) s v

theorem wiredExecFromMemory (o : Ordinary r) : WiredFromMemory r := by
  intro root depth a k sp ret s h ptr top room low di facts users
  obtain ⟨check,install⟩ := execServices o a
  exact sys_execve_from_memory o h ptr top room (Nat.le_trans (by decide) a.deep) low di facts users
    (resolveExecCb o a.path) (elfValidateCb o check)
    (ofilePutNonPipe_discharged o a.links (Nat.le_trans (by decide) a.deep))
    (imageCommitCb o (Nat.le_trans (by decide) a.deep) install) (procExitCb o a.deep a.abort)

theorem wiredExecCallbacks (o : Ordinary r) (a : ExecInputs r root depth) :
    ExecCallbacks r root depth := Unified.execCallbacks o (execAccess o a)

open Kernel.Spec.PacketFilter (FilterConfig)
variable {cfg : FilterConfig} {buf len : Word}

structure NetworkAccess (r : KernelRun) (root : Word) (cfg : FilterConfig) : Prop where
  admin : NicAdmin.Env r root
  done : NicDone.Env r root
  filter : FilterAccess r root cfg
  budget : BudgetAccess r root
  ingress : IngressAccess r root cfg

theorem networkCallbacks (o : Ordinary r) (a : NetworkAccess r root cfg) :
    NicSys.EthFilterCb r root cfg ∧ NicSys.TxBudgetCb r root ∧
    NicSys.CompleteTxCb r root ∧ NicSys.EthIngressCb r root cfg :=
  ⟨ethFilterCb o a.filter,txBudgetCb o a.budget,NicAdmin.completeTxCb o a.admin a.done,
    ethIngressCb o a.ingress⟩

theorem sysNetTx (o : Ordinary r) (a : NetworkAccess r root cfg)
    (env : NicSys.Runtime r root) (h : Reached r k root 0x2094b0)
    (caller : NicSys.Caller r k sp ret) (deep : stackFloor + 0x100 ≤ sp.toNat)
    (args : NicSys.Args r k (Roles.procAddr s) buf len) (cp : NicSys.CopyDmaCb r root) :
    ∃ l, NicSys.Returned r k l root sp ret (R r l 0) (NicSys.All sp) ∧
      NicSys.TxAnswer r k l root sp ret s buf len cp cfg :=
  NicAdmin.sys_net_tx o a.admin a.done env h caller deep args cp
    (ethFilterCb o a.filter) (txBudgetCb o a.budget)

theorem sysNetRx (o : Ordinary r) (a : NetworkAccess r root cfg)
    (env : NicSys.Runtime r root) (h : Reached r k root 0x2096d0)
    (caller : NicSys.Caller r k sp ret) (deep : stackFloor + 0x100 ≤ sp.toNat)
    (args : NicSys.Args r k (Roles.procAddr s) buf len) (cp : NicSys.CopyDmaCb r root) :
    ∃ l, NicSys.Returned r k l root sp ret (R r l 0) (NicSys.All sp) ∧
      NicSys.RxAnswer r k l root sp s buf len cp cfg :=
  NicSys.sys_net_rx o env h caller deep args cp (ethIngressCb o a.ingress)

end JobChannel.HTTPS.Agent.Release
