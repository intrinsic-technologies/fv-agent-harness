import Harness.Proofs.ProcessTransportPollStableWalk
import Harness.Proofs.ProcessTransportPollProtectedOptionKind
import Harness.Proofs.ProcessTransportPollProtectedOptionCursor
import Harness.Proofs.HighMainCertPath
import Harness.Proofs.ProcessTransportProtectedStack

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll.Trace
attribute [local instance] SiteScope.noFill
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Global

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u : X86.State σ} {i j : Nat}

structure OptionPath (s t : X86.State σ) (i : Nat) : Prop extends At t i where
  walk : PollWalk 0x100060130 s t
  keep : Keep s t [1]
  delta : Binary.Change s t peer_mss.toNat (peer_mss.toNat+2)

theorem OptionPath.path (p : StablePath 0 s t i) (k : Keep s t [1]) : OptionPath s t i :=
  ⟨p.toAt,p.pollNet,k,.still p.mem⟩

theorem OptionPath.join (p : OptionPath s t i) (q : OptionPath t u j) : OptionPath s u j :=
  ⟨q.toAt,p.walk.join q.walk,fun r free => (q.keep r free).trans (p.keep r free),
    p.delta.then q.delta⟩

theorem optionMss [StackModel σ] [Separate σ] (p : At s 0x91c) (access : GlobalAccess s)
    (h : Scan s) :
    ∃ t, OptionPath s t 0x939 ∨ OptionPath s t 0x93e ∧ 2 ≤ ((gpr t 1).setWidth 8).toNat := by
  obtain ⟨a,pa,ga⟩ := (StablePath.start (top := 0) p).edit (op := op91c p.wide) 0x920 1 _
    (pinned91c p.wide) ⟨p.ip,h.read access 1 1 (by decide)⟩ rfl rfl
  obtain ⟨b,pb,gb,_⟩ := pa.plain (op := op920 p.wide) 0x923
    (pinned920 p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.branch (op := op923 p.wide) 0x939 0x925 5
    (pinned923 p.wide) pb.ip rfl rfl
  have kc : Keep s c [1] := by
    intro r free
    rw [gc,gb,ga,setReg,ite_eq_right (by simpa using free)]
  split at pc
  · exact ⟨c,.inl (.path pc kc)⟩
  obtain ⟨d,pd,gd⟩ := pc.edit (op := op925 p.wide) 0x92a 1 _
    (pinned925 p.wide) ⟨pc.ip,(h.keep kc).read (access.same pc.mem) 2 2 (by decide)⟩ rfl rfl
  obtain ⟨e,pe,ge⟩ := pd.edit (op := op92a p.wide) 0x92e 1 _
    (pinned92a p.wide) pd.ip rfl rfl
  have slot : DataWritable e peer_mss 2 := (access.same pe.mem).write (by decide)
  obtain ⟨f,pf,w⟩ := packetStore (op := op92e p.wide) pe.toAt 0x935 peer_mss
    ((gpr e 1).setWidth 16) slot (by decide) (pinned92e p.wide) ⟨pe.ip,slot⟩ rfl rfl
  obtain ⟨g,pg,gg⟩ := (StablePath.start (top := 0) pf).edit (op := op935 p.wide) 0x937 1
    (mergeGPR 8 4 (gpr f 1)) (pinned935 p.wide) pf.ip rfl rfl
  obtain ⟨t,pt,gt,_⟩ := pg.plain (op := op937 p.wide) 0x93e
    (pinned937 p.wide) pg.ip rfl rfl
  have four : (gpr t 1).setWidth 8 = 4 := by
    rw [gt,gg]
    exact (Refine.setWidth_mergeGPR (n := 8) (k := 8) (4#8) (gpr f 1)
      (by decide) (by decide)).trans (BitVec.setWidth_eq _)
  refine ⟨t,.inr ⟨⟨pt.toAt,((pe.pollNet.join (w.pollBefore (by decide))).join pt.pollNet),?_,
    (Binary.Change.still pe.mem).then (w.change.then (.still pt.mem))⟩,by rw [four]; decide⟩⟩
  intro r free
  have ne : r ≠ 1 := by simpa using free
  rw [gt,gg,w.regs,ge,gd]
  simp only [setReg,ne,ite_false]
  exact kc r free

theorem scanOption [StackModel σ] [Separate σ] (p : At s 0x904) (access : GlobalAccess s)
    (h : Scan s) :
    ∃ t, OptionPath s t 0x951 ∨ OptionPath s t 0x941 ∧
      1 ≤ (gpr t 1).toNat ∧ (gpr t 1).toNat ≤ 255 := by
  have finish : ∀ {u}, OptionPath s u 0x93e → 2 ≤ ((gpr u 1).setWidth 8).toNat →
      ∃ t, OptionPath s t 0x941 ∧ 1 ≤ (gpr t 1).toNat ∧ (gpr t 1).toNat ≤ 255 := by
    intro u path pos
    obtain ⟨t,pt,lo,hi,kt⟩ := extendSize path.toAt pos
    exact ⟨t,path.join (.path pt kt),lo,hi⟩
  have check : ∀ {u}, OptionPath s u 0x939 →
      ∃ t, OptionPath s t 0x951 ∨ OptionPath s t 0x941 ∧
        1 ≤ (gpr t 1).toNat ∧ (gpr t 1).toNat ≤ 255 := by
    intro u path
    obtain ⟨v,route,gv⟩ := checkSize path.toAt
    have keep : Keep u v [1] := fun j _ => congrFun gv j
    rcases route with pv | ⟨pv,size⟩
    · exact ⟨v,.inl (path.join (.path pv keep))⟩
    obtain ⟨t,result⟩ := finish (path.join (.path pv keep)) size
    exact ⟨t,.inr result⟩
  obtain ⟨a,route,ka⟩ := readKind p access h
  rcases route with pa | ⟨pa,one⟩ | pa | pa
  · exact ⟨a,.inl (.path pa ka)⟩
  · exact ⟨a,.inr ⟨.path pa ka,by rw [one]; decide,by rw [one]; decide⟩⟩
  · have path := OptionPath.path pa ka
    obtain ⟨b,next⟩ := optionMss pa.toAt (access.same pa.mem) (h.keep ka)
    rcases next with pb | ⟨pb,size⟩
    · exact check (path.join pb)
    obtain ⟨t,result⟩ := finish (path.join pb) size
    exact ⟨t,.inr result⟩
  · exact check (.path pa ka)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll.Trace
