import Harness.Proofs.BootStorage
import Harness.Proofs.RamfsWiring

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

open Low.ElfExec (FileData)
variable {start : Nat}

section Storage
open Low.Ramfs
open _root_.JobChannel.Harness (chunkMax)
open _root_.JobChannel.Harness.Workspace (fragment slice applyEdit)

inductive StorageTrace (r : KernelRun) (start : Nat) : Nat → Prop where
  | initial : StorageTrace r start start
  | same {k l : Nat} (prior : StorageTrace r start k)
      (eq : SameFilesystem (M r l) (M r k)) : StorageTrace r start l
  | frame {k l : Nat} {P : Word → Prop} (prior : StorageTrace r start k)
      (fl : Flow r k l P)
      (off : ∀ x, P x → ¬ AllocationByte x ∧ (x.toNat < 0x20d000 ∨ 0x20d008 ≤ x.toNat)) :
      StorageTrace r start l
  | write {k l : Nat} {root ret : Word} {i : Fin 256} {off n done : Nat} {io : KernelBuffer} (prior : StorageTrace r start k)
      (w : KernelWrite io r k l root ret i off n done) : StorageTrace r start l

private theorem poolFlow {P : Word → Prop} (fl : Flow r k l P)
    (base : pool (M r l) = pool (M r k)) (words : wordCount (M r l) = wordCount (M r k))
    (p : ReadPool (M r k)) : ReadPool (M r l) := by
  refine ⟨⟨p.boot.lo,p.boot.hi,fun j hj => fl.live _ (.inl ?_) (p.boot.live j hj)⟩,?_⟩
  · rw [Pipes.small_add (by change 0x20d000+j < 0x1600000; omega)]
    change 0x20d000+j < 0x1600000
    omega
  · intro b nz le j hj
    rw [capacity,words] at le
    have page := p.pages b nz le j hj
    have eq : blockAddr (M r l) b j = blockAddr (M r k) b j := by rw [blockAddr,base]; rfl
    rw [eq]
    exact ⟨page.1,page.2.1,fl.live _ (.inr (.inr page.1)) page.2.2⟩

structure StorageState (r : KernelRun) (start k : Nat) : Prop where
  live : Resident (M r k)
  inv : RamfsInvariants (M r k)
  pages : ReadPool (M r k)
  base : pool (M r k) = pool (M r start)

theorem StorageTrace.state (path : StorageTrace r start k)
    (call : StorageBootCall r start) (o : Ordinary r) (pages : ReadPool (M r start)) :
    StorageState r start k := by
  induction path with
  | initial =>
    obtain ⟨_,live,inv,_⟩ := call.bootStorage o
    exact ⟨live,inv,pages,rfl⟩
  | same _ eq ih =>
    refine ⟨?_,eq.inv ih.inv,eq.pages ih.pages,?_⟩
    · intro x lo hi
      rw [eq.low x (by omega) (.inr lo)]
      exact ih.live x lo hi
    · exact (eq.load 0x20d000 64 (by decide) (by decide)).trans ih.base
  | @frame k l P _ fl off ih =>
    have same : AllocFrame (M r k) (M r l) :=
      fun x hx => fl.frame x (.inl hx.low) (fun hit => (off x hit).1 hx)
    have base : pool (M r l) = pool (M r k) := by
      apply flowMemLoadEq fl 0x20d000 64 (by decide)
      intro j hj hit
      have := (off _ hit).2
      rw [Pipes.small_add (by change 0x20d000+j < 0x1600000; omega)] at this
      change 0x20d000+j < 0x20d000 ∨ 0x20d008 ≤ 0x20d000+j at this
      omega
    have words : wordCount (M r l) = wordCount (M r k) := by
      have eq : RamfsMut.sameArea (M r k) (M r l) 0x20d008 0x20d010 :=
        fun x lo hi => same x (.inl ⟨lo,hi⟩)
      rw [wordCount,eq.load _ _ (by decide) (by decide) (by decide)]
      rfl
    exact ⟨ih.live.flow fl,same.inv ih.inv,poolFlow fl base words ih.pages,base.trans ih.base⟩
  | @write k l root ret i off n done io _ w ih =>
    refine ⟨ih.live.flow w.flow,?_,poolFlow w.flow w.bytes.base w.bytes.count ih.pages,
      w.bytes.base.trans ih.base⟩
    by_cases zero : done = 0
    · exact (w.stopped zero ih.inv).1
    exact (w.pages zero).preserve ih.inv

structure BootStorageRefinement (r : KernelRun) (start : Nat) : Prop where
  read : ∀ {k : Nat} {root ret off len : Word} {i : Fin 256} {io : KernelBuffer}
    (_h : Entering r k root 0x203380 ret 7)
    (_space : Space (r.state k).cpu.external (reg (stage r k) 4) 9)
    (_trace : StorageTrace r start k) (_map : Direct.Mapped r k root)
    (_poolOk : ReadPool (M r start))
    (_arg : lo (stage r k) 7 = BitVec.ofNat 32 i.val) (_si : reg (stage r k) 6 = off)
    (_dx : reg (stage r k) 2 = io.base) (_cx : reg (stage r k) 1 = len)
    (_area : Clearable (r.state k).cpu.external io.base
      (readLen (r.state k).cpu.external i off.toNat len.toNat)),
    let n := readLen (r.state k).cpu.external i off.toNat len.toNat
    ∃ t, SyscallResult r k t root ret (reg (stage r k) 4) (num n)
        (BufferMask io (reg (stage r k) 4) 0 n) ∧
      buffer (r.state t).cpu.external io.byte n =
        slice (inodeBytes (r.state k).cpu.external i) off.toNat len.toNat ∧
      StorageTrace r start t ∧ RamfsInvariants (r.state t).cpu.external
  write : ∀ {k off n : Nat} {root ret : Word} {i : Fin 256} {io : KernelBuffer}
    (_h : Entering r k root 0x203470 ret 15)
    (_space : Space (r.state k).cpu.external (reg (stage r k) 4) 17)
    (_trace : StorageTrace r start k) (_tables : LiveTables (r.state k).cpu.external)
    (_map : Direct.Mapped r k root) (_buf : Clearable (r.state k).cpu.external io.base n)
    (_arg : lo (stage r k) 7 = BitVec.ofNat 32 i.val)
    (_si : reg (stage r k) 6 = num off) (_dx : reg (stage r k) 2 = io.base)
    (_cx : reg (stage r k) 1 = num n) (_pos : 0 < n)
    (_pages : ReadPool (M r start)) (_aligned : (pool (M r start)).toNat%4096 = 0)
    (_gen : generation (M r k) i ≠ 0) (_idx : i.val ≠ 0) (_limit : off+n ≤ 8388608)
    (_cap : n ≤ chunkMax)
    (files : Harness.Workspace.Store) (id : Harness.Workspace.Inode)
    (_atId : files id = inodeBytes (r.state k).cpu.external i),
    let data := buffer (r.state k).cpu.external io.byte n
    ∃ t done, KernelWrite io r k t root ret i off n done ∧
      StorageTrace r start t ∧ RamfsInvariants (r.state t).cpu.external ∧
      inodeBytes (r.state t).cpu.external i = (if done = 0 then files id
        else applyEdit files (.patch id off (fragment data done)) id) ∧
      ∀ q, q ≠ i → inodeBytes (r.state t).cpu.external q = inodeBytes (r.state k).cpu.external q

theorem bootStorageRefinement (o : Ordinary r) (call : StorageBootCall r start) :
    BootStorageRefinement r start := by
  constructor
  · intro k root ret off len i io h space trace map pages arg si dx cx area
    have st := trace.state call o pages
    obtain ⟨t,res,data,inv⟩ := ramfsRead_refines_read (io := io) o h space st.live map
      st.pages st.inv arg si dx cx area
    have hi := h.stack.words.first.hi
    have := io.low
    have := io.high
    have size : fileSize (r.state k).cpu.external i ≤ 8388608 := st.inv.size i
    have cap : readLen (r.state k).cpu.external i off.toNat len.toNat ≤ 8388608 := by unfold readLen; omega
    have eq : SameDisk (M r t) (M r k) := by
      refine ⟨fun x hx => res.flow.frame x (.inl (by omega)) ?_,
        fun x hx => res.flow.frame x (.inr hx) ?_⟩
      · unfold BufferMask StackPart; omega
      · unfold remoteByte at hx; unfold BufferMask StackPart; omega
    exact ⟨t,res,data,trace.same eq.filesystem,inv⟩
  · intro k off n root ret i io h space trace tables map buf arg si dx cx pos pages aligned
      gen idx limit cap files id eq
    have st := trace.state call o pages
    have spec : CanWrite (M r k) i off n :=
      ⟨st.inv,st.pages,by rw [st.base]; exact aligned,gen,idx,limit⟩
    obtain ⟨t,done,w,inv,edit,other⟩ := ramfsWrite_refines_patch (io := io) o h space st.live
      tables map buf arg si dx cx pos spec cap files id eq
    exact ⟨t,done,w,trace.write w,inv,edit,other⟩

end Storage

structure BootReadAccess (r : KernelRun) (start : Nat) (root : Word) (depth : Nat) (file : FileData) : Prop where
  deep : 9 ≤ depth
  inputs : ∀ {k ret sp inode off} {dst : Nat → Word} {n : Nat},
    AtCall r k root 0x203380 ret sp inode off (Direct.virtualAt (dst 0)) (num n) →
    ret.toNat < 2^32 → Space (M r k) sp depth →
    0 < n → n ≤ 4096 → ElfExec.Range (M r k) dst n →
    (∀ j < n, ∀ b < n, dst j = dst b → j = b) →
    StorageTrace r start k ∧
    ∃ i : Fin 256, lo (stage r k) 7 = BitVec.ofNat 32 i.val ∧
      (off.toNat < Ramfs.fileSize (M r k) i →
        Direct.Mapped r k root ∧
        ∃ io : ReadTargets.Output, io.base = dst 0 ∧
        ReadTargets.DisjointPool (M r k) io (Ramfs.readLen (M r k) i off.toNat n) ∧
        ∀ j < n, off.toNat+j < Ramfs.fileSize (M r k) i →
          file inode (off.toNat+j) = some (Ramfs.ramfsByte (M r k) i (off.toNat+j)))

theorem BootReadAccess.read {file : FileData} (a : BootReadAccess r start root depth file)
    (o : Ordinary r) (call : StorageBootCall r start) (pages : Ramfs.ReadPool (M r start)) :
    ReadAccess r root depth file := by
  refine ⟨a.deep,?_⟩
  intro k ret sp inode off dst n e low room pos cap area inj
  obtain ⟨trace,i,arg,data⟩ := a.inputs (dst := dst) (n := n) e low room pos cap area inj
  have st := trace.state call o pages
  exact ⟨st.live,i,arg,fun lt => ⟨(data lt).1,st.pages,st.inv,(data lt).2⟩⟩

structure BootAbort (r : KernelRun) (start : Nat) (root : Word) : Prop where
  hardware : Sched.Hardware r
  ready : ∀ {k sp s}, Reached r k root 0x200f70 → R r k 4 = sp →
    Contains (M r k) sp 0x201c48 → R r k 7 = Roles.procAddr s → R r k 6 = 9 →
    LiveTables (M r k) → FdValidTable (M r k) s → PipeIdxValid (M r k) →
    UnmapBank r k s ∧ Sched.IsRoot root ∧
    D r k 0x20d010 64 = c6iMetalLayout.kernelPml4 ∧
    D r k (slotEntry s) 64 = c6iMetalLayout.slotPml4 s ∧
    D r k (UserRoot s) 64 = c6iMetalLayout.slotPml4 s ∧
    exitRoot (M r k) root s = root
  cwd : ∀ {j s}, Reached r j root 0x200fab → R r j 3 = Sched.proc s →
    StorageTrace r start j ∧ ∃ i : Fin 256, R r j 7 = num i.val
  compatible : ∀ {k l sp s}, R r k 6 = 9 → ProcExited r k l root 0x201c48 sp s →
    fixedPart (stage r l) = fixedPart (stage r k) ∧
    StableOutside r k l (ExitRest sp s) (ExecExitWrites sp s)

theorem BootAbort.exitAccess (a : BootAbort r start root) (o : Ordinary r)
    (call : StorageBootCall r start) (hist : LinkHistory r start root)
    (pages : Ramfs.ReadPool (M r start)) : ExitAccess r root := by
  refine ⟨a.hardware,?_,a.compatible⟩
  intro k sp s h ptr top di si live valid pipes
  obtain ⟨bank,rt,boot,slot,cr3,rootEq⟩ := a.ready h ptr top di si live valid pipes
  refine ⟨⟨live,bank,rt,boot,slot,cr3,valid,pipes,call.links o hist,?_⟩,rootEq⟩
  intro j e bx
  obtain ⟨trace,i,reg⟩ := a.cwd e bx
  have st := trace.state call o pages
  exact ⟨st.live,i,reg,st.inv.blockBounds i⟩

structure BootExecAccess (r : KernelRun) (start : Nat) (root : Word) (depth : Nat) : Prop where
  deep : 15 ≤ depth
  pages : Ramfs.ReadPool (M r start)
  path : ExecPathAccess r root depth
  abort : BootAbort r start root
  validate : ∀ {k sp s}, Reached r k root 0x201bde → R r k 4 = execSP sp → R r k 5 = sp-8 →
    R r k 3 = Roles.procAddr s → Space (M r k) (execSP sp) (depth+5) →
    ∃ j n file, Flow r k j (ExecScratch (execBase sp)) ∧
      Entering r j root 0x205f00 0x201c12 6 ∧
      R r j 4 + 8 = execSP sp ∧ R r j 5 = sp-8 ∧ R r j 3 = Roles.procAddr s ∧
      BootReadAccess r start root n file ∧ ElfExec.InfoFree (R r j 4) (R r j 6) ∧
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
    ∃ n file, BootReadAccess r start root n file ∧ PageAccess r root ∧ ResetAccess r root ∧
      ElfExec.CommitAccess (ElfExec.commitFrame r k root s) n file
  support : ∀ {k l s}, ElfExec.Committed r k l root 0x201c36 s → TrailSupport r k l

theorem BootExecAccess.services (a : BootExecAccess r start root depth) (o : Ordinary r)
    (call : StorageBootCall r start) (hist : LinkHistory r start root) :
    ExecServices r root depth := by
  refine ⟨a.deep,call.links o hist,a.path,a.abort.exitAccess o call hist a.pages,
    ?_,a.frame,a.unmap,?_,a.support⟩
  · intro k sp s h ptr bp bx room
    obtain ⟨j,n,file,fl,e,p,b,c,read,free,g⟩ := a.validate h ptr bp bx room
    exact ⟨j,n,file,fl,e,p,b,c,read.read o call a.pages,free,g⟩
  · intro k s bp h di si dx
    obtain ⟨eq,n,file,read,page,reset,g⟩ := a.commit h di si dx
    exact ⟨eq,n,file,read.read o call a.pages,page,reset,g⟩

def BootWiredFromMemory (r : KernelRun) (start : Nat) : Prop :=
  ∀ {root depth}, LinkHistory r start root → BootExecAccess r start root depth → ∀ {k sp ret s},
    Reached r k root 0x201980 → R r k 4 = sp → Contains (M r k) sp ret →
    Space (M r k) sp (depth+20) → ret.toNat < 2^32 → R r k 7 = Roles.procAddr s →
    ExecFacts (M r k) s → ExecVec.UserVectors r k root s →
    ∃ l v, SyscallResult r k l root ret sp v (ExecWrites sp) ∧
      ExecOutcome (M r k) (M r l) s v

theorem wiredExecFromBoot (o : Ordinary r) (call : StorageBootCall r start) :
    BootWiredFromMemory r start := by
  intro root depth hist a
  exact wiredExecFromMemory o (a.services o call hist)

structure BootExec (r : KernelRun) (start : Nat) : Prop where
  services : ∀ {root depth}, LinkHistory r start root → BootExecAccess r start root depth →
    ExecServices r root depth
  execute : BootWiredFromMemory r start
  storage : BootStorageRefinement r start

theorem bootExec (o : Ordinary r) (call : StorageBootCall r start) : BootExec r start :=
  ⟨fun hist a => a.services o call hist,wiredExecFromBoot o call,bootStorageRefinement o call⟩

end JobChannel.HTTPS.Agent.Release
