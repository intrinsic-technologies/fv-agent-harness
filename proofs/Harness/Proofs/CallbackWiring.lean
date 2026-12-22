import Harness.Proofs.DispatchFull
import Harness.Proofs.RoleFd
import Harness.Proofs.SysExecve
import Harness.Proofs.ProcExit
import Harness.Proofs.RamfsMutate
import Harness.Proofs.ElfValidate
import Harness.Proofs.ImageCommit
import Harness.Proofs.EthFilter
import Harness.Proofs.EthIngress
import Harness.Proofs.TxBudget
import Harness.Proofs.NicSysAdapters

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace JobChannel.HTTPS.Agent.Unified

open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Low Low.Loop Low.Channel
open Low.Sched (M D R)
open Low.Direct (Flow StackPart Protected)

variable {r : KernelRun} {k l depth : Nat} {root ret sp tf v : Word} {s : Fin 16}

theorem globalConfinement_preserved_sys_close {depth : Nat} (hdepth : 5 ≤ depth)
    (o : Ordinary r) (h : Reached r k root 0x202ac0)
    (hsp : reg (stage r k) 4 = sp) (hret : Contains (r.state k).cpu.external sp ret)
    (hspace : Space (r.state k).cpu.external sp (depth + 2)) (hlow : ret.toNat < 2^32)
    (live : LiveTables (r.state k).cpu.external) {slot : Fin 16} {fd : Fin 32} {idx : Fin 128}
    (hproc : reg (stage r k) 7 = Roles.procAddr slot)
    (hfd : reg (stage r k) 6 = num fd.val)
    (hof : fdOfile (r.state k).cpu.external slot fd = idx.val + 1)
    (hpv : PipeIdxValid (r.state k).cpu.external)
    (links : ValidRamfsLinks r root)
    (hconf : GlobalConfinement (r.state k).cpu.external) :
    ∃ l,
      SyscallResult r k l root ret sp 0 (FdLifecycleMask sp slot) ∧
      GlobalConfinement (r.state l).cpu.external :=
  Channel.globalConfinement_preserved_sys_close (by omega) o h hsp hret hspace hlow live
    hproc hfd hof hpv (ofilePutNonPipe_discharged o links hdepth) hconf

theorem globalConfinement_preserved_fd_close_all {depth : Nat} (hdepth : 5 ≤ depth)
    (o : Ordinary r) (h : Reached r k root 0x2022c0)
    (hsp : reg (stage r k) 4 = sp) (hret : Contains (r.state k).cpu.external sp ret)
    (hspace : Space (r.state k).cpu.external sp (depth + 4)) (hlow : ret.toNat < 2^32)
    (live : LiveTables (r.state k).cpu.external) {slot : Fin 16}
    (hproc : reg (stage r k) 7 = Roles.procAddr slot)
    (hvalid : FdValidTable (r.state k).cpu.external slot)
    (hpv : PipeIdxValid (r.state k).cpu.external)
    (links : ValidRamfsLinks r root)
    (hconf : GlobalConfinement (r.state k).cpu.external) :
    ∃ l,
      OfilePutResult r k l root ret sp (FdLifecycleMask sp slot) ∧
      (∀ j : Fin 32, fdOfile (r.state l).cpu.external slot j = 0) ∧
      GlobalConfinement (r.state l).cpu.external :=
  Channel.globalConfinement_preserved_fd_close_all (by omega) o h hsp hret hspace hlow live
    hproc hvalid hpv (ofilePutNonPipe_discharged o links hdepth) hconf

theorem globalConfinement_preserved_fd_close_on_exec {depth : Nat} (hdepth : 5 ≤ depth)
    (o : Ordinary r) (h : Reached r k root 0x202310)
    (hsp : reg (stage r k) 4 = sp) (hret : Contains (r.state k).cpu.external sp ret)
    (hspace : Space (r.state k).cpu.external sp (depth + 4)) (hlow : ret.toNat < 2^32)
    (live : LiveTables (r.state k).cpu.external) {slot : Fin 16}
    (hproc : reg (stage r k) 7 = Roles.procAddr slot)
    (hvalid : FdValidTable (r.state k).cpu.external slot)
    (hpv : PipeIdxValid (r.state k).cpu.external)
    (links : ValidRamfsLinks r root)
    (hconf : GlobalConfinement (r.state k).cpu.external) :
    ∃ l,
      OfilePutResult r k l root ret sp (FdLifecycleMask sp slot) ∧
      (∀ j : Fin 32, ∀ d : Harness.Pipe, ∀ wr : Bool,
        fdOfile (r.state l).cpu.external slot j ≠ (Pipes.object d wr).val + 1) ∧
      GlobalConfinement (r.state l).cpu.external :=
  Channel.globalConfinement_preserved_fd_close_on_exec (by omega) o h hsp hret hspace hlow live
    hproc hvalid hpv (ofilePutNonPipe_discharged o links hdepth) hconf

theorem globalConfinement_preserved_sys_dup2 {depth : Nat} (hdepth : 5 ≤ depth)
    (o : Ordinary r) (h : Reached r k root 0x202df0)
    (hsp : reg (stage r k) 4 = sp) (hret : Contains (r.state k).cpu.external sp ret)
    (hspace : Space (r.state k).cpu.external sp (depth + 6)) (hlow : ret.toNat < 2^32)
    (live : LiveTables (r.state k).cpu.external) {slot : Fin 16} {oldfd newfd : Fin 32} {oldIdx : Fin 128}
    (hne : oldfd ≠ newfd)
    (hproc : reg (stage r k) 7 = Roles.procAddr slot)
    (hold : reg (stage r k) 6 = num oldfd.val)
    (hnew : reg (stage r k) 2 = num newfd.val)
    (hof : fdOfile (r.state k).cpu.external slot oldfd = oldIdx.val + 1)
    (hvalid : FdValidTable (r.state k).cpu.external slot)
    (hopen : ofileRefs (r.state k).cpu.external oldIdx ≠ 0#32 ∨
      (ofileKind (r.state k).cpu.external oldIdx ≠ 3#32 ∧ ofileKind (r.state k).cpu.external oldIdx ≠ 4#32))
    (hpv : PipeIdxValid (r.state k).cpu.external)
    (links : ValidRamfsLinks r root)
    (hconf : GlobalConfinement (r.state k).cpu.external) :
    ∃ l,
      SyscallResult r k l root ret sp (num newfd.val) (FdLifecycleMask sp slot) ∧
      (fdFlags (r.state l).cpu.external slot newfd &&& 2#8) =
        (fdFlags (r.state k).cpu.external slot oldfd &&& 2#8) ∧
      GlobalConfinement (r.state l).cpu.external :=
  Channel.globalConfinement_preserved_sys_dup2 (by omega) o h hsp hret hspace hlow live
    hne hproc hold hnew hof hvalid hopen hpv (ofilePutNonPipe_discharged o links hdepth) hconf

def StableOutside (r : KernelRun) (k l : Nat) (wide narrow : Word → Prop) :=
  ∀ j, k ≤ j → j < l → ∀ x, wide x → ¬ narrow x → (M r (j+1))[x]? = (M r j)[x]?

private theorem stableEnd {P Q : Word → Prop} (h : StableOutside r k l P Q)
    (le : k ≤ l) (x : Word) (p : P x) (q : ¬ Q x) : (M r l)[x]? = (M r k)[x]? := by
  induction l with
  | zero =>
    have e : k = 0 := by omega
    subst k
    rfl
  | succ n ih =>
    by_cases hn : k ≤ n
    · exact (h n hn (by omega) x p q).trans (ih (fun j a b => h j a (by omega)) hn)
    · have e : k = n+1 := by omega
      subst k
      rfl

private theorem refineFlow {P Q : Word → Prop} (f : Flow r k l P)
    (h : StableOutside r k l P Q) : Flow r k l Q := by
  refine ⟨f.order,f.quiet,f.fixed,?_,?_,f.live⟩
  · intro j a b x lo off
    by_cases hit : P x
    · exact h j a b x hit off
    · exact f.tick j a b x lo hit
  · intro x hx off
    by_cases hit : P x
    · exact stableEnd h f.order x hit off
    · exact f.frame x hx hit

variable {i : Fin 256}

private theorem nodeOffset (i : Fin 256) (n : Nat) :
    RamfsMut.node i + num n = inoField i n := by
  unfold RamfsMut.node inoField num
  rw [← BitVec.ofNat_add]

private theorem blockEq (m : Ram) (i : Fin 256) (j : Nat) :
    RamfsMut.block m i j = memLoad m (inoBlock i j) 32 := by
  unfold RamfsMut.block RamfsMut.field inoBlock
  rw [nodeOffset]

private theorem finalEq (m : Ram) (i : Fin 256) :
    RamfsMut.releasable m i ↔ FinalRef m i := by
  unfold RamfsMut.releasable RamfsMut.field
  rw [nodeOffset,nodeOffset]
  rfl

private theorem clearBit (b : Nat) (w : Word) (a : BitVec 32) :
    (clearWord (b/64) w a).getLsbD (b%64) = true ↔
      w.getLsbD (b%64) = true ∧ a.toNat ≠ b+1 := by
  unfold clearWord
  split
  · next h =>
    have nz : a.toNat ≠ 0 := fun eq => h.1 (BitVec.eq_of_toNat_eq eq)
    have e := h.2
    have mask : (blockMask a).getLsbD (b%64) = true ↔ (a.toNat-1)%64 ≠ b%64 :=
      (by decide : ∀ x y : Fin 64,
        ((0xfffffffffffffffe#64).rotateLeft x.val).getLsbD y.val = true ↔ x.val ≠ y.val)
          ⟨_,Nat.mod_lt _ (by decide)⟩ ⟨_,Nat.mod_lt _ (by decide)⟩
    rw [BitVec.getLsbD_and,Bool.and_eq_true,mask]
    refine and_congr Iff.rfl (not_congr ?_)
    constructor
    · intro eq
      have sum := Nat.mod_add_div (a.toNat-1) 64
      rw [eq,e,Nat.mod_add_div] at sum
      omega
    · intro eq
      rw [eq,Nat.add_sub_cancel]
  · next h =>
    have ne : a.toNat ≠ b+1 := by
      intro eq
      exact h ⟨by intro z; rw [z] at eq; change 0 = b+1 at eq; omega, by omega⟩
    exact ⟨fun h => ⟨h,ne⟩, And.left⟩

private theorem bitmapBits (m : Ram) (i : Fin 256) (b n : Nat) :
    (bitmapAfter m i (b/64) n).getLsbD (b%64) = true ↔
      RamfsMut.bitSet m b = true ∧ ∀ j < n, (RamfsMut.block m i j).toNat ≠ b+1 := by
  induction n with
  | zero => exact ⟨fun h => ⟨h,by intros; omega⟩, And.left⟩
  | succ n ih =>
    rw [bitmapAfter,clearBit,ih,← blockEq]
    constructor
    · rintro ⟨⟨h,old⟩,last⟩
      refine ⟨h,fun j hj => ?_⟩
      by_cases eq : j = n
      · exact eq.symm ▸ last
      · exact old j (by omega)
    · rintro ⟨h,all⟩
      exact ⟨⟨h,fun j hj => all j (by omega)⟩,all n (by omega)⟩

theorem truncated_of_scan (done : Truncated r k l i) :
    RamfsMut.Truncated (M r k) (M r l) i := by
  refine ⟨?_,?_,?_⟩
  · change memLoad _ (RamfsMut.node i + num 8) 64 = _
    rw [nodeOffset]
    exact done.2
  · intro j hj
    rw [blockEq]
    exact (done.1.1 j hj).1
  · intro b hb
    change (D r l (bitmapWord (b/64)) 64).getLsbD (b%64) = true ↔ _
    rw [done.1.2 _ (by omega)]
    exact bitmapBits _ _ _ _

private theorem headerOrBlocks {x : Word} (hit : InodeBytes i x) :
    RangeMask (RamfsMut.node i) 104 x ∨ RamfsMut.truncateMask i x := by
  have base := RamfsMut.node_val i
  have start : (RamfsMut.node i + 104).toNat = (RamfsMut.node i).toNat + 104 :=
    Pipes.small_add (a := RamfsMut.node i) (i := 104) (by omega)
  unfold InodeBytes at hit
  by_cases h : x.toNat < (RamfsMut.node i).toNat + 104
  · exact .inl ⟨by omega,h⟩
  · exact .inr (.inr (.inl ⟨by omega,by omega⟩))

structure PutAccess (r : KernelRun) (root : Word) : Prop where
  stack : ∀ {k pc sp ret}, (pc = 0x203270 ∨ pc = 0x2032e0) →
    RamfsMut.Caller r k root pc sp ret → Direct.Mapped r k root →
    Cell (M r k) sp ∧ Space (M r k) sp 1
  bounds : ∀ {k pc i}, (pc = 0x203270 ∨ (pc = 0x2032e0 ∧ FinalRef (M r k) i)) →
    Reached r k root pc → lo (stage r k) 7 = RamfsMut.ix i → BlockBounds (M r k) i
  fields : ∀ {k l sp ret i pc}, (pc = 0x203270 ∨ (pc = 0x2032e0 ∧ FinalRef (M r k) i)) →
    RamfsMut.Caller r k root pc sp ret → lo (stage r k) 7 = RamfsMut.ix i →
    OfilePutResult r k l root ret sp (PutWrites sp i) →
    StableOutside r k l (RangeMask (RamfsMut.node i) 104)
      (if pc = 0x203270 then RamfsMut.truncateMask i
      else RamfsMut.forgetMask i)

private theorem ramLiveOfTables {m : Ram} (t : RamfsMut.Tables m) : RamLive m :=
  fun x lo hi => t x (by omega) (by omega)

private theorem bitmapMask {x : Word} (h : BitmapBytes x) :
    RamfsMut.truncateMask i x := .inr (.inr h)

theorem ramfsTruncateCb (o : Ordinary r) (a : PutAccess r root) : RamfsMut.TruncateABI r root := by
  intro k ret sp i e map tables arg
  obtain ⟨cell,room⟩ := a.stack (.inl rfl) e map
  have top : Contains (M r k) sp ret := ⟨cell,e.val⟩
  obtain ⟨l,res,done⟩ := ramfs_truncate o e.reach e.ptr top room e.low arg
    (ramLiveOfTables tables) (a.bounds (.inl rfl) e.reach arg)
  refine ⟨l,⟨e.reach,e.ptr,top,⟨res.dest,res.rsp,rfl,res.callee,refineFlow res.flow ?_⟩⟩,
    arg,truncated_of_scan done⟩
  intro j lo hi x hit off
  rcases hit with stack|node|bitmap
  · exact False.elim (off (.inl stack))
  · rcases headerOrBlocks node with hdr|blocks
    · exact a.fields (.inl rfl) e arg res j lo hi x hdr (fun m => off (.inr m))
    · exact False.elim (off (.inr blocks))
  · exact False.elim (off (.inr (bitmapMask bitmap)))

theorem ramfsInodePutCb (o : Ordinary r) (a : PutAccess r root) : RamfsMut.PutABI r root := by
  intro k ret sp i e map tables arg
  obtain ⟨cell,room⟩ := a.stack (.inr rfl) e map
  have top : Contains (M r k) sp ret := ⟨cell,e.val⟩
  obtain ⟨l,res,done,skip⟩ := ramfs_inode_put o e.reach e.ptr top room e.low arg
    (ramLiveOfTables tables) (fun f => a.bounds (.inr ⟨rfl,f⟩) e.reach arg)
  refine ⟨l,⟨e.reach,e.ptr,top,⟨res.dest,res.rsp,rfl,res.callee,?_⟩⟩,arg,?_⟩
  · by_cases fin : FinalRef (M r k) i
    · have rel := (finalEq _ _).mpr fin
      apply refineFlow res.flow
      intro j lo hi x hit off
      rcases hit with stack|node|bitmap
      · exact False.elim (off (.inl stack))
      · rcases headerOrBlocks node with hdr|blocks
        · exact a.fields (.inr ⟨rfl,fin⟩) e arg res j lo hi x hdr (fun m => off (.inr ⟨rel,m⟩))
        · exact False.elim (off (.inr ⟨rel,.inl blocks⟩))
      · exact False.elim (off (.inr ⟨rel,.inl (bitmapMask bitmap)⟩))
    · exact (skip fin).allow fun _ => Or.inl
  · intro rel
    obtain ⟨trunc,id0,mode,name⟩ := done ((finalEq _ _).mp rel)
    refine ⟨truncated_of_scan trunc,id0,?_,?_⟩
    · unfold RamfsMut.field
      rw [nodeOffset]
      exact mode
    · change memLoad _ (RamfsMut.node i + num 40) 8 = _
      rw [nodeOffset]
      exact name

open Kernel.Spec.PacketFilter
variable {cfg : FilterConfig}

structure PacketAccess (r : KernelRun) (root : Word) (cfg : FilterConfig)
    (pc : Word) (mask : Word → Word → Prop) : Prop where
  stack : ∀ {k sp ret}, Reached r k root pc → NicSys.Caller r k sp ret → Cell (M r k) sp
  buffer : ∀ {k sp ret frame len}, Reached r k root pc → NicSys.Caller r k sp ret →
    R r k 7 = 0x62a9c0 → R r k 6 = frame → R r k 2 = len →
    NicSys.Dma frame → frame.toNat + len.toNat ≤ 0x1630000 →
    ∃ f : ByteArray, len.toNat = f.size ∧ Net.Buffer (M r k) frame f.size (PacketFilter.byteAt f) ∧
      (54 ≤ f.size → f.size ≤ 1514 → Net.StoredPacket r k frame 0x62a9c0 cfg f (mask sp))
  keep : ∀ {k l sp ret b}, Reached r k root pc → NicSys.Caller r k sp ret →
    Net.Returned r k l root sp ret (mask sp) b →
    ∀ j, callee j → j ≠ 4 → R r l j = R r k j

structure FilterAccess (r : KernelRun) (root : Word) (cfg : FilterConfig) : Prop
    extends PacketAccess r root cfg 0x206520 Net.Egress.scratch where
  saves : ∀ {k sp ret}, Reached r k root 0x206520 → NicSys.Caller r k sp ret →
    Cell (M r k) (sp-8) ∧ Cell (M r k) (sp-8-8)

abbrev IngressAccess (r : KernelRun) (root : Word) (cfg : FilterConfig) :=
  PacketAccess r root cfg 0x207560 (fun _ => Net.noneAt)

theorem ethFilterCb (o : Ordinary r) (a : FilterAccess r root cfg) :
    NicSys.EthFilterCb r root cfg := by
  constructor
  intro k sp ret frame len h c di si dx dma hi _ _
  obtain ⟨f,size,buf,pkt⟩ := a.buffer h c di si dx dma hi
  obtain ⟨bp,bx⟩ := a.saves h c
  obtain ⟨l,res,_⟩ := eth_filter_check o h si di ((congrArg BitVec.toNat dx).trans size)
    c.ptr ⟨a.stack h c,c.top⟩ c.low bp bx pkt
  exact ⟨l,f,⟨size,buf.val⟩,NicSys.AbiReturn.ofPacket res.dest res.trace.toFlow
    res.trace.cpu res.ptr res.val (a.keep h c res)⟩

theorem ethIngressCb (o : Ordinary r) (a : IngressAccess r root cfg) :
    NicSys.EthIngressCb r root cfg := by
  constructor
  intro k sp ret frame len h c di si dx dma hi
  obtain ⟨f,size,buf,pkt⟩ := a.buffer h c di si dx dma hi
  obtain ⟨l,res,_⟩ := eth_ingress_check o h si di ((congrArg BitVec.toNat dx).trans size)
    c.ptr ⟨a.stack h c,c.top⟩ c.low pkt
  exact ⟨l,f,⟨size,buf.val⟩,NicSys.AbiReturn.ofPacket res.dest res.trace.toFlow
    res.trace.cpu res.ptr res.val (a.keep h c res)⟩

structure BudgetAccess (r : KernelRun) (root : Word) : Prop where
  stack : ∀ {k sp ret}, Reached r k root 0x2077e0 → NicSys.Caller r k sp ret →
    Cell (M r k) sp ∧ Cell (M r k) (sp-8)
  words : ∀ {k}, Reached r k root 0x2077e0 → ∀ a : Word,
    a = 0x62a988 ∨ a = 0x62a990 ∨ a = 0x20c3a8 ∨ a = 0x20c3b0 → Backed (M r k) a 8
  keep : ∀ {k l sp ret f b mf mb len paid}, Reached r k root 0x2077e0 →
    NicSys.Caller r k sp ret → Net.Budget.Result r k l root sp ret f b mf mb len paid →
    ∀ j, callee j → j ≠ 4 → j ≠ 5 → R r l j = R r k j

theorem txBudgetCb (o : Ordinary r) (a : BudgetAccess r root) :
    NicSys.TxBudgetCb r root := by
  constructor
  intro k sp ret len h c di
  have inp : Net.Budget.Inputs r k sp ret (D r k 0x62a988 64) (D r k 0x62a990 64)
      (D r k 0x20c3a8 64) (D r k 0x20c3b0 64) len :=
    ⟨c.ptr,⟨(a.stack h c).1,c.top⟩,c.low,(a.stack h c).2,di,
      ⟨a.words h _ (.inl rfl),by decide,rfl⟩,
      ⟨a.words h _ (.inr (.inl rfl)),by decide,rfl⟩,
      ⟨a.words h _ (.inr (.inr (.inl rfl))),by decide,rfl⟩,
      ⟨a.words h _ (.inr (.inr (.inr rfl))),by decide,rfl⟩⟩
  have finish {l paid} (res : Net.Budget.Result r k l root sp ret (D r k 0x62a988 64)
      (D r k 0x62a990 64) (D r k 0x20c3a8 64) (D r k 0x20c3b0 64) len paid) :
      NicSys.AbiReturn r k l root sp ret (NicSys.boolWord paid) (NicSys.ChargeMask sp paid) ∧
      NicSys.Charge r k l len paid :=
    NicSys.AbiReturn.ofBudget res.dest res.trace.toFlow res.trace.cpu res.stack res.restored
      res.result rfl rfl res.count res.total (a.keep h c res)
  rcases tx_budget_charge o h inp with ⟨_,yes⟩ | ⟨_,n,_,no⟩
  · exact ⟨k+21,true,finish yes⟩
  · exact ⟨k+n,false,finish no⟩

structure ExitAccess (r : KernelRun) (root : Word) : Prop where
  hardware : Sched.Hardware r
  ready : ∀ {k sp s}, Reached r k root 0x200f70 → R r k 4 = sp →
    Contains (M r k) sp 0x201c48 → R r k 7 = Roles.procAddr s → R r k 6 = 9 →
    LiveTables (M r k) → FdValidTable (M r k) s → PipeIdxValid (M r k) →
    ExitReady r k root s ∧ exitRoot (M r k) root s = root
  compatible : ∀ {k l sp s}, R r k 6 = 9 → ProcExited r k l root 0x201c48 sp s →
    fixedPart (stage r l) = fixedPart (stage r k) ∧
    StableOutside r k l (ExitRest sp s) (ExecExitWrites sp s)

theorem procExitCb (o : Ordinary r) (deep : 15 ≤ depth) (a : ExitAccess r root) :
    ProcExitCb r root depth := by
  intro k sp s h ptr top room di si live valid pipes
  obtain ⟨ready,eq⟩ := a.ready h ptr top di si live valid pipes
  obtain ⟨l,e⟩ := proc_exit o a.hardware h ptr top (room.limit deep) (by decide) di ready
  obtain ⟨fixed,stable⟩ := a.compatible si e
  have f := e.back.flow
  have wide : Flow r k l (ExitWrites sp s) :=
    ⟨f.order,f.quiet,fixed,f.tick,f.frame,f.live⟩
  refine ⟨l,⟨eq ▸ e.back.dest,e.back.rsp,e.back.callee,refineFlow wide ?_⟩,
    fun j => (e.closed.1 j).1⟩
  intro j lo hi x hit off
  exact hit.elim (fun fd => False.elim (off (.inl fd))) (fun rest => stable j lo hi x rest off)

structure TrailSupport (r : KernelRun) (k l : Nat) : Prop where
  fixed : fixedPart (stage r l) = fixedPart (stage r k)
  live : ∀ x, Protected x → ((M r k)[x]?).isSome → ((M r l)[x]?).isSome

private theorem trailFlow {A : Nat → Prop} (t : Sched.Trail r k l A) (a : TrailSupport r k l) :
    Flow r k l (fun x => A x.toNat) :=
  ⟨t.order,t.quiet,a.fixed,t.tick,t.frame,a.live⟩

structure ValidateAccess (r : KernelRun) (root : Word) (depth : Nat) : Prop where
  setup : ∀ {k sp s}, Reached r k root 0x201bde → R r k 4 = execSP sp → R r k 5 = sp-8 →
    R r k 3 = Roles.procAddr s → Space (M r k) (execSP sp) depth →
    ∃ j n file, Flow r k j (ExecScratch (execBase sp)) ∧
      Entering r j root 0x205f00 0x201c12 6 ∧
      R r j 4 + 8 = execSP sp ∧ R r j 5 = sp-8 ∧ R r j 3 = Roles.procAddr s ∧
      ElfExec.RamfsReadCb r root n file ∧ ElfExec.InfoFree (R r j 4) (R r j 6) ∧
      ElfExec.ValidateAccess (ElfExec.validateFrame r j root) n file
  frame : ∀ {j l sp}, Entering r j root 0x205f00 0x201c12 6 →
    R r j 4 + 8 = execSP sp → R r j 5 = sp-8 → ElfExec.Validated r j l root 0x201c12 →
    TrailSupport r j l ∧ StableOutside r j l
      (fun x => ElfExec.validateChanges (R r j 4) (R r j 6) x.toNat) (ExecScratch (execBase sp))

theorem elfValidateCb (o : Ordinary r) (a : ValidateAccess r root depth) :
    ElfValidateCb r root depth := by
  intro k sp s h ptr bp bx room
  obtain ⟨j,n,file,pre,entry,rsp,base,slot,read,free,access⟩ := a.setup h ptr bp bx room
  obtain ⟨l,ok⟩ := ElfExec.elf_validate o read entry free access
  obtain ⟨support,stable⟩ := a.frame entry rsp base ok
  have res := ok.returned
  exact ⟨l,res.dest,pre.trans (refineFlow (trailFlow res.trail support) stable),res.ptr.trans rsp,
    (res.keep 5 (by decide) (by decide)).trans base,
    (res.keep 3 (by decide) (by decide)).trans slot⟩

structure CommitAccess (r : KernelRun) (root : Word) : Prop where
  unmap : ElfExec.UnmapAllCb r root
  setup : ∀ {k s bp}, Entering r k root 0x2016d0 0x201c36 11 →
    R r k 7 = Roles.procAddr s → R r k 6 = bp + (0xb0#8).signExtend 64 →
    R r k 2 = bp + (0x98#8).signExtend 64 →
    ElfExec.afterUnmap (M r k) root s = root ∧
    ∃ n file, ElfExec.RamfsReadCb r (ElfExec.afterUnmap (M r k) root s) n file ∧
      ElfExec.UserMapPageCb r (ElfExec.afterUnmap (M r k) root s) ∧
      ElfExec.ProcResetCb r (ElfExec.afterUnmap (M r k) root s) ∧
      ElfExec.CommitAccess (ElfExec.commitFrame r k root s) n file
  support : ∀ {k l s}, ElfExec.Committed r k l root 0x201c36 s → TrailSupport r k l

private theorem imageMask {x : Word} (h : ElfExec.commitChanges s sp x.toNat) :
    ImageWrites sp s x := by
  have u := (ElfExec.layoutData s).1
  have p := (ElfExec.layoutData s).2.2.2
  unfold ElfExec.commitChanges ElfExec.loadChanges ElfExec.pageChanges ElfExec.leaves
    ElfExec.resetChanges ElfExec.procBytes ElfExec.userBytes Sched.area Sched.localStack at h
  unfold ImageWrites StackPart ProcRange
  omega

theorem imageCommitCb (o : Ordinary r) (deep : 11 ≤ depth) (a : CommitAccess r root) :
    ImageCommitCb r root depth := by
  intro k sp bp s h ptr top room di si dx
  subst sp
  have e : Entering r k root 0x2016d0 0x201c36 11 :=
    ⟨h,Stack.start (room.limit deep) top,by decide⟩
  obtain ⟨eq,n,file,read,maps,reset,g⟩ := a.setup e di si dx
  obtain ⟨l,ok⟩ := ElfExec.image_commit o a.unmap read maps reset e di g
  have res := ok.returned
  have dest := res.dest
  rw [eq] at dest
  exact ⟨l,R r l 0,dest,res.ptr,rfl,res.keep,
    (trailFlow res.trail (a.support ok)).allow (fun _ => imageMask)⟩

structure ExecAccess (r : KernelRun) (root : Word) (depth : Nat) : Prop where
  deep : 15 ≤ depth
  links : ValidRamfsLinks r root
  resolve : ResolveExecCb r root depth
  vectors : ExecVecInputs r root (depth+5)
  validate : ValidateAccess r root (depth+5)
  install : CommitAccess r root
  abort : ExitAccess r root

theorem execCallbacks (o : Ordinary r) (a : ExecAccess r root depth) :
    ExecCallbacks r root depth := by
  have deep := a.deep
  have copies := execCopyVec_discharged o (by omega : 12 ≤ depth+5) a.vectors
  exact ⟨a.resolve,copies false,copies true,elfValidateCb o a.validate,
   ofilePutNonPipe_discharged o a.links (Nat.le_trans (by decide) a.deep),
   imageCommitCb o (Nat.le_trans (by decide) a.deep) a.install,procExitCb o a.deep a.abort⟩

end JobChannel.HTTPS.Agent.Unified
