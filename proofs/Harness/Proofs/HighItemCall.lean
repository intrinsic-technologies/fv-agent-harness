import Harness.Proofs.HighItemIdentifier
import Harness.Proofs.HighItemLengths
import Harness.Proofs.HighItemTools
import Harness.Proofs.HighItemParts
import Harness.Proofs.ProcessService.HighRememberInvoke
import Harness.Proofs.ProcessService.HighLabelSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.ProjectItem
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u : X86.State σ} {m : σ} {i j k pc : Nat} {x : Word}
  {bs xs ys : Bytes}

variable {seen : List Bytes}

variable {items : List Item}

open Transport (SafeReturn CertWalk CertCursor CertStep HighStrcmp)
open Projection (Writes Inner)

variable {tab : Table} {f : Fields.Index}

variable [Separate σ] [StackModel σ]

theorem rememberID (exit : HighEpilogue) (memorise : HighRemember)
    (p : Calling s t m 0x3c29 tab seen items f) (bits : gpr t 13 = BitVec.ofNat 64 (f.get 15)) :
    match Projection.remember tab (f.get 14) seen with
    | none => Reject s
    | some next => ∃ u, Calling s u m 0x3c3a tab next items f ∧ gpr u 13 = BitVec.ofNat 64 (f.get 15) := by
  obtain ⟨b,hb,gb⟩ := step3c29 (CertCursor.start (p.site callFound)) (p.read 128 8 (by decide) (by decide))
  have key : gpr b 7 = BitVec.ofNat 64 (f.get 14) := by rw [gb,p.bp]; exact p.key
  have pb := p.later hb (by rw [gb]; rfl) (by rw [gb]; rfl) (by rw [gb]; rfl) (by rw [gb]; rfl) (by rw [gb]; rfl)
  obtain ⟨c,w,callStep⟩ := step3c2d (pb.site callFound) pb.pushRoom
  have inv := pb.invoke p.ro w (Nat.lt_of_lt_of_le (by decide) p.wide)
  have res := inv.certRemember memorise callStep pb.table pb.names (by rw [dword,key]; exact u32_narrow) (p.below 14)
  cases e : Projection.remember tab (f.get 14) seen with
  | none =>
    rw [e] at res
    obtain ⟨d,r,ch,walk⟩ := res
    have pd : InReply s d 0x3c32 0 := ⟨pb.afterRemember r ch,pb.safe,pb.cert.join walk⟩
    obtain ⟨y,hy,gy,fy⟩ := step3c32 (CertCursor.start (pd.site callFound))
    obtain ⟨u,hu,gu⟩ := step3c34 hy
    rw [fy,dword,r.result] at hu
    exact rejectProjection exit (pd.later hu (by rw [gu,gy]) (by rw [gu,gy]) (by rw [gu,gy]))
      (by rw [dword,gu,gy,r.saved 15 (by decide)]; exact pb.zero)
  | some next =>
    rw [e] at res
    obtain ⟨d,r,ch,ids,walk⟩ := res
    have pd := pb.remembered r ch ids walk
    obtain ⟨y,hy,gy,fy⟩ := step3c32 (CertCursor.start (pd.site callFound))
    obtain ⟨u,hu,gu⟩ := step3c34 hy
    rw [fy,dword,r.result] at hu
    exact ⟨u,pd.later hu (by rw [gu,gy]) (by rw [gu,gy]) (by rw [gu,gy]) (by rw [gu,gy]) (by rw [gu,gy]),
      by rw [gu,gy,r.saved 13 (by decide),gb]; exact bits⟩

theorem stageCall (exit : HighEpilogue) (insert : HighAdd)
    {tool : Tool} (p : Calling s t m 0x3e1f tab seen items f)
    (tag : dword t 6 = BitVec.ofNat 32 tool.tag.toNat)
    (key : (tab.row (f.get 14)).string = some xs)
    (args : (tab.row (f.get 16)).string = some ys) :
    ItemResult s m tab (if items.length < 8 ∧ (serialize items).length + added (f.get 14) xs ys ≤ 1048576
      then some (seen,items ++ [.call ⟨tool,xs,ys⟩]) else none) := by
  obtain ⟨b,hb,gb⟩ := step3e1f (CertCursor.start (p.site moreFound))
  have pb := p.later hb (by rw [gb]; rfl) (by rw [gb]; rfl) (by rw [gb]; rfl) (by rw [gb]; rfl) (by rw [gb]; rfl)
  obtain ⟨c,hc,gc⟩ := step3e26 (CertCursor.start (pb.site moreFound)) (pb.read 128 8 (by decide) (by decide))
  have pc := pb.later hc (by rw [gc]; rfl) (by rw [gc]; rfl) (by rw [gc]; rfl) (by rw [gc]; rfl) (by rw [gc]; rfl)
  obtain ⟨d,hd,gd⟩ := step3e2a (CertCursor.start (pc.site moreFound)) (pc.read 136 8 (by decide) (by decide))
  have pd := pc.later hd (by rw [gd]; rfl) (by rw [gd]; rfl) (by rw [gd]; rfl) (by rw [gd]; rfl) (by rw [gd]; rfl)
  obtain ⟨e,w,callStep⟩ := step3e31 (pd.site moreFound) pd.pushRoom
  have inv := pd.invoke p.ro w (Nat.lt_of_lt_of_le (by decide) p.wide)
  have := inv.spNat
  have := pd.spNat
  have := p.args.depth
  have := p.args.localNat 480 (by decide)
  have idReg : gpr d 2 = BitVec.ofNat 64 (f.get 14) := by
    rw [gd,gc,pb.bp]; exact pb.key
  have dataReg : gpr d 1 = BitVec.ofNat 64 (f.get 16) := by
    rw [gd,pc.bp]; exact pc.payload
  have nz := p.present key
  obtain ⟨a,batch⟩ := inv.addArgs (tag := tool.tag.toNat) (id := f.get 14) (xs := xs)
    p.args (by rw [gd,gc,gb,p.bp]; rfl) (by omega) pd.batch (by rw [dword,gd,gc,gb]; exact tag)
    (by rw [dword,idReg]; exact u32_narrow) (by rw [dword,dataReg]; exact u32_narrow)
    (by rw [ite_eq_right nz]; exact pd.str key) (pd.str args)
  have addr : stackTop e = pcAt 0x3e36 := by
    change memLoad e.external (stackPtr e) 64 = _
    rw [inv.sp,inv.slot]
  have run := insert (inv.site stageFound) a (by rw [addr]; decide)
  have push : Changed d.external e.external (Inner s) :=
    inv.diff.widen (by unfold Inner Spills; intros; omega)
  split at run
  · next ok =>
    rw [ite_eq_left ok]
    obtain ⟨r,result,walk⟩ := run
    have ret := inv.back result.result
    have diff : Changed d.external r.external (Inner s) := push.trans
      (result.delta.widen (by
        intro j hj
        rcases hj with spill|wr
        · unfold Spills at spill; unfold Inner; omega
        · have area := p.args.addArea result.row wr
          unfold BatchArea at area; unfold Inner; omega))
    have pr := pd.batchChange ret diff (batch.call (cmd := ⟨tool,xs,ys⟩) a result nz) (.cons callStep walk)
    exact passItem pr.toAt pr.changes (by rw [dword,ret.result]; rfl)
  · next bad =>
    rw [ite_eq_right bad]
    obtain ⟨r,result,delta,walk⟩ := run
    have ret := inv.back result
    have diff := push.trans (delta.widen (by unfold Inner Spills; intros; omega))
    exact failItem exit ⟨⟨pd.after ret diff (by unfold Inner ReplyLocal; intros; omega),
      pd.safe,pd.cert.join (.cons callStep walk)⟩,
      by rw [dword,ret.saved 15 (by decide)]; exact pd.zero,by rw [dword,ret.result]; rfl⟩

theorem call_run (exit : HighEpilogue) (memorise : HighRemember) (cmp : HighStrcmp) (insert : HighAdd)
    (p : Parsed s t m 0x3b33 tab seen items f) :
    ItemResult s m tab (Projection.call tab f seen items) := by
  simp only [Projection.call,guard,Option.bind_eq_bind,Option.bind,Option.pure_def]
  have r := keyCheck exit p
  cases key : (tab.row (f.get 14)).string with
  | none => rw [key] at r; exact r
  | some keyBytes =>
    rw [key] at r
    dsimp only at r ⊢
    by_cases validKey : keyBytes ≠ [] ∧ keyBytes.length ≤ 64
    case neg => rw [ite_eq_right validKey] at r ⊢; exact r
    rw [ite_eq_left validKey] at r ⊢
    obtain ⟨b,pb,idx,name⟩ := r
    have arg := argsCheck exit pb idx name
    cases args : (tab.row (f.get 16)).string with
    | none => rw [args] at arg; exact arg
    | some payload =>
      rw [args] at arg
      dsimp only at arg ⊢
      by_cases validArgs : payload ≠ [] ∧ payload.length ≤ 65536
      case neg => rw [ite_eq_right validArgs] at arg ⊢; exact arg
      rw [ite_eq_left validArgs] at arg ⊢
      obtain ⟨c,pc,nc,ac⟩ := arg
      have chars := validateID exit pc nc ac key validKey.1
      by_cases alphabet : keyBytes.all idChar = true
      case neg => rw [ite_eq_right alphabet] at chars ⊢; exact chars
      rw [ite_eq_left alphabet] at chars ⊢
      obtain ⟨d,pd,ad⟩ := chars
      have ids := rememberID exit memorise pd ad
      cases memo : Projection.remember tab (f.get 14) seen with
      | none => rw [memo] at ids; exact ids
      | some next =>
        rw [memo] at ids
        obtain ⟨e,pe,ae⟩ := ids
        have names := nameCheck exit pe ae
        cases nm : (tab.row (f.get 15)).string with
        | none => rw [nm] at names; exact names
        | some bs =>
          rw [nm] at names
          obtain ⟨g,pg,ag⟩ := names
          have tools := lookupName exit cmp pg nm ag
          dsimp only
          cases choice : Provider.byName bs with
          | none => rw [choice] at tools; exact tools
          | some tool =>
            rw [choice] at tools
            obtain ⟨h,ph,tag⟩ := tools
            have done := stageCall exit insert (tool := tool) ph tag key args
            split at done
            · next ok => rw [ite_eq_left ok]; exact done
            · next bad => rw [ite_eq_right bad]; exact done

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.ProjectItem
