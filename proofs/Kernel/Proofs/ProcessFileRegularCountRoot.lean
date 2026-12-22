import Kernel.Proofs.ProcessPathSemanticsPlan
import Kernel.Proofs.ProcessFilesFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Transport Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Spec.Guarantees.ProcessView.Files (Path Inode AtPath normalized)
open Direct.FsRun (lm)
open Direct.NetRun.DenialVisit (Widen)
open SlotModel SlotModel.FsRun SlotModel.FsRun.Resolve
open ProcessFiles.Ordinary (Cost)
open ProcessPath (Raw Query Links ExactCopy copyPlan ofComplete domainOfComplete)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {a b : PlatformState} {k j : Nat} {s ret : Addr} {i : Fin 16} {x y z : View}

omit [Kernel.Proofs.NetworkConfig] in
private theorem copiedRaw {m : Ram} {buf : Addr} (h : Terminated m buf j) :
    ∃ raw : List UInt8, raw.length = j ∧ Raw m buf raw := by
  let bytes := List.ofFn fun l : Fin j => UInt8.ofBitVec (memLoad m (buf + bump l.val) 8)
  have len : bytes.length = j := List.length_ofFn
  have read (l : Nat) (lt : l < bytes.length) :
      memLoad m (buf + bump l) 8 = bytes[l].toBitVec := by
    simp only [bytes,List.getElem_ofFn]
  refine ⟨bytes,len,⟨?_,read⟩⟩
  intro bad
  obtain ⟨l,lt,zero⟩ := List.getElem_of_mem bad
  have early := read l lt
  rw [zero] at early
  have eq := (h.test (k := l) (by omega)).mp early
  omega

omit [Kernel.Proofs.NetworkConfig] in
private theorem copiedLookup (copy : Copied x s ret y)
    (done : PathWalk.Complete x y s ret i z) (ok : z.regs[0] = 0)
    {m : Ram} (links : Links m) (agree : MetaAgree m x.ram)
    {base : Path} {dir : Inode} (rooted : AtPath m base dir)
    (cwdEq : dir.val = (Resolve.cwd x.ram i).toNat)
    (u : Inode) (idx : u.val = (memLoad z.ram x.regs[8] 32).toNat) :
    ∃ path, AtPath m path u := by
  obtain ⟨_,n,ax,small,answer⟩ := done.2 ok
  have value : y.regs[0].toNat = n := by
    rw [ax,bump,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have term : Terminated y.ram x.regs[2] n := by
    rcases copy.outcome with (neg | neg) | ⟨r,eq,term⟩
    · rw [neg] at value
      change 0xffffffffffffffea = n at value
      omega
    · rw [neg] at value
      change 0xfffffffffffffff2 = n at value
      omega
    have := term.small
    rw [eq,bump,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at value
    exact value ▸ term
  obtain ⟨raw,len,data⟩ := copiedRaw term
  have start : ∃ (base : Path) (v : Inode), AtPath m base v ∧
      v.val = (ProcessPath.start x y i).toNat := by
    unfold ProcessPath.start startAt
    split
    · exact ⟨[],0,.root,rfl⟩
    · exact ⟨base,dir,rooted,cwdEq⟩
  obtain ⟨path,v,found,beg⟩ := start
  have query : Query x y i n m raw (normalized path raw) :=
    ⟨links,agree,data,len,path,v,found,beg,rfl⟩
  exact ⟨_,(answer.lookup query z rfl).present u idx⟩

private def reachedRoot (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (a : PlatformState) (i : Fin 16) (s ret : Addr) (t : Nat) (c : PlatformState) : Prop :=
  CallResult w e sig k a s ret t c ∧
    ∃ z, ProcessPath.Post a i s ret z ∧ Matches z (view c) ∧ ProcessPath.DomainPost (view a) z ∧
      (z.regs[0] = 0 → ∀ {m : Ram}, Links m → MetaAgree m (view a).ram →
        ∀ {base : Path} {dir : Inode}, AtPath m base dir →
        dir.val = (Resolve.cwd (view a).ram i).toNat → ∀ u : Inode,
        u.val = (memLoad z.ram (view a).regs[8] 32).toNat → ∃ path, AtPath m path u)

private theorem walkRoot (handler : KernelHandler w e sig) (inputs : FamilyFiles.ResolveInputs w e i a)
    (span : Span e sig (CopyTick w e sig) k a j b)
    (rd : SlotModel.HighCert.Ready w e b) (ks : KernelState b) (keep : SlotModel.Kept a b)
    (data : SlotModel.DataKept a b) (hb : restricted w b.cpu.external)
    (copy : Copied (view a) s ret y) (bytes : ExactCopy a i y) (same : Matches y (view b))
    (st : Stack s) (caller : (view a).regs[7] = proc lm i) (buf : Buffer (view a).regs[2])
    (name : NameBuf (view a).regs[9])
    (sep : Separate (view a).regs[2] 256 (view a).regs[9] 61) (out : Outputs (view a) s)
    (low : ret.toNat < 2^30) :
    ∃ m, Cost e sig (WalkTickX w e sig) m j b (reachedRoot w e sig k a i s ret) := by
  obtain ⟨m,walk⟩ :=
    Kernel.Proofs.FileReplay.Kernel.Proofs.Registry.PC.PhysicalJournal.Checked.SlotModel.FsRun.Resolve.PathWalk.resolve
      copy st buf name sep out low caller inputs.cwd inputs.parents
  have tail := ProcessFiles.Ordinary.follow (i := j) (P := Widen Registry.PC.Journal.kept)
    (Widen.input fun _ => Registry.PC.Journal.kept_input) handler rd.toReady ks walk same
  refine ⟨m,CopyGuard.Caller.PlanCost.weaken (CopyGuard.Caller.PlanCost.history tail) ?_⟩
  rintro l c ⟨path,_,ready',seg',keep',data',_,z,done,matched⟩
  have old := path.map (Q := WalkTick w e sig) fun _ _ _ _ _ hit => walkKept hit
  refine ⟨⟨ready',seg',keep.trans keep',data.trans data',walkRestricted old hb,
    ⟨z,done.1.original,matched⟩,j,b,span,old⟩,z,ofComplete done bytes,matched,domainOfComplete done,?_⟩
  intro ok m links agree base dir rooted cwdEq u idx
  exact copiedLookup copy done ok links agree rooted cwdEq u idx

theorem resolveRoot (handler : KernelHandler w e sig) (inputs : FamilyFiles.ResolveInputs w e i a)
    (seg : KernelState a) (hm : restricted w a.cpu.external)
    (pc : (view a).pc = 0x203f10) (sp : (view a).regs[4] = s+184) (st : Stack s)
    (target : memLoad (view a).ram (s+184) 64 = ret)
    (caller : (view a).regs[7] = proc lm i) (buf : Buffer (view a).regs[2])
    (name : NameBuf (view a).regs[9])
    (sep : Separate (view a).regs[2] 256 (view a).regs[9] 61) (out : Outputs (view a) s)
    (low : ret.toNat < 2^30) :
    ∃ cost, Cost e sig (CallTickS w e sig) cost k a (fun t c =>
      CallResult w e sig k a s ret t c ∧
      ∃ z, ProcessPath.Post a i s ret z ∧ Matches z (view c) ∧ ProcessPath.DomainPost (view a) z ∧
        (z.regs[0] = 0 → ∀ {m : Ram}, Links m → MetaAgree m (view a).ram →
          ∀ {base : Path} {dir : Inode}, AtPath m base dir →
          dir.val = (Resolve.cwd (view a).ram i).toNat → ∀ u : Inode,
          u.val = (memLoad z.ram (view a).regs[8] 32).toNat → ∃ path, AtPath m path u)) := by
  obtain ⟨m,pre⟩ := copyPlan (k := k) handler inputs seg pc sp st target caller buf
  suffices ∃ l, Cost e sig (CallTickS w e sig) (17+m+l) k a (reachedRoot w e sig k a i s ret) by
    obtain ⟨l,run⟩ := this
    exact ⟨17+m+l,run⟩
  apply CopyGuard.Caller.bindVariable (CopyGuard.Caller.PlanCost.map (Q := CallTickS w e sig)
    (CopyGuard.Caller.PlanCost.history pre) fun _ _ _ _ _ hit => Or.inl hit)
  rintro j b ⟨span,_,rd,ks,keep,data,y,⟨copy,bytes⟩,same,_⟩
  have old := span.map (Q := CopyTick w e sig) fun _ _ _ _ _ hit => copyKept hit.1.1
  have hb := old.fold (fun _ d => restricted w d.cpu.external) hm
    (fun _ _ _ _ prev _ hit => hit.1.1.retain prev)
  obtain ⟨l,tail⟩ := walkRoot handler inputs old rd ks keep data hb copy bytes same.direct st caller buf
    name sep out low
  exact ⟨l,CopyGuard.Caller.PlanCost.map tail fun _ _ _ _ _ hit => Or.inr hit⟩

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
