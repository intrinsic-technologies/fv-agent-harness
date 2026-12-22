import Harness.Proofs.HighMainReplyProtectedSpec
import Harness.Proofs.HighMainCallsSpec
import Harness.Proofs.HighMainCallsProtectedSpec
import Harness.Proofs.HighMainCertPath

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Code
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

private theorem deliveryArgs {root s a : Slot.CPU} {key : Option Bytes} {loop : Main.Loop}
    {raw : Bytes} (h : Code.Response root s key loop raw)
    (call : Code.Invoke s a 0x2bc7 0x4aff 0)
    (ptr : gpr a 7 = gpr s 3) (len : gpr a 6 = (dword s 0).setWidth 64)
    (keep : Keep s a [4,7,6]) :
    Code.HistoryCall .receive root s a 0x2bc7 0x4aff key loop.history raw := by
  have size : dword s 0 = BitVec.ofNat 32 raw.length := by
    rw [←h.length,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  rw [size] at len
  exact historyCall h.ctx call (by decide) keep (ptr.trans h.addr) len h.bound h.data

theorem replyCall (calls : Calls) : ReplyCall := by
  intro root s key loop raw h
  obtain ⟨a,cert,call,ptr,len,keep⟩ := calls.deliverCall (n := 0) (h.ctx.base.saved h.here (by decide))
  exact ⟨a,cert,deliveryArgs h call ptr len keep⟩

theorem protectedReplyCall (calls : ProtectedCalls) : ProtectedReplyCall := by
  intro root s key loop raw h
  have stack := h.ctx.stack
  obtain ⟨a,cert,call,ptr,len,keep⟩ := calls.deliverCall (n := 0) (h.ctx.base.saved h.here (by decide))
    (by change 0x103ef1000 + 8 ≤ _; omega)
  exact ⟨a,cert,deliveryArgs h call ptr len keep⟩

section
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s : X86.State σ}

private theorem testEdge {i : Nat} {op : ToolsArgs.Instruction σ}
    (h : At s i) (next : Nat)
    (pin : Slice ServiceElf.image op.off op.raw) (pre : op.pre s)
    (dst : (op.effect s).rip = pcAt next) (put : (op.effect s).writes = [])
    (safe : SafeEdge i (pcAt next)) (ordinary : ProtectedOffset next)
    (off : op.off = i := by rfl) (lo : i < 0x4c6e := by decide)
    (site : SiteAt i op.raw.length s op.pre := by transport_site) :
    ∃ t, CertStep s t ∧ ProtectedPath s t next ∧ gpr t = gpr s ∧ (op.effect s).Holds s t := by
  obtain ⟨t,step,r,e,m⟩ := Ops.advance (i := op) pin h.mapped h.ready pre
  rw [put] at m
  have edge := CertStep.ofStep h op pre pin lo (by rw [e.rip,dst]; exact safe) step off site
  refine ⟨t,edge,(ProtectedPath.start h).next edge r (e.rip.trans dst) m ordinary,?_,e⟩
  exact funext fun k => e.agrees.agree (.reg k) (by
    cases f : (op.effect s).flags <;> simp [Effect.components,put,f]) rfl

variable [DataModel σ]

private theorem testLength (h : At s 0x4aff) :
    ∃ x t, CertStep s x ∧ At x 0x4b01 ∧ CertStep x t ∧
      ProtectedPath s t (if (dword s 2).toNat = 0 then 0x4bf6 else 0x4b07) ∧ gpr t = gpr s := by
  obtain ⟨a,ea,pa,ga,f⟩ := testEdge (op := op4aff h.wide) h 0x4b01
    (pinned4aff h.wide) h.ip rfl rfl (by decide) (by decide)
  obtain ⟨t,et,pt,gt,_⟩ := testEdge (op := op4b01 h.wide) pa.toAt
    (if cond a 4 then 0x4bf6 else 0x4b07) (pinned4b01 h.wide) pa.ip
    (by change (if cond a 4 then pcAt 0x4bf6 else pcAt 0x4b07) = _
        cases cond a 4 <;> rfl) rfl (by split <;> decide) (by split <;> decide)
  have z : (CoreTransfer.status a).ZF = ((dword s 2 &&& dword s 2) == 0) := f.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self] at pt
  have eq : (dword s 2 == 0) = true ↔ (dword s 2).toNat = 0 := by
    rw [beq_iff_eq,←BitVec.toNat_inj]; rfl
  simp only [eq] at pt
  exact ⟨a,t,ea,pa.toAt,et,pa.join pt,gt.trans ga⟩

private theorem accountReply (h : At s 0x4b07) (r : DataReadable s (gpr s 5 + (-52#64)) 4) :
    ∃ t, ProtectedPath s t 0x4b16 ∧ gpr t 8 = gpr s 0 ∧ dword t 9 = dword s 2 ∧
      dword t 12 = budget s - dword s 12 ∧ Keep s t [3,8,9,12] := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op4b07 h.wide) 0x4b0a 8
    (gpr s 0) (pinned4b07 h.wide) h.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op4b0a h.wide) 0x4b0d 9
    ((dword a 2).setWidth 64) (pinned4b0a h.wide) pa.ip rfl rfl
  have bp : gpr b 5 = gpr s 5 := by rw [gb,ga]; rfl
  have same : budget b = budget s := by rw [budget,budget,bp,pb.mem]
  have rd : DataReadable b (gpr b 5 + (-52#64)) 4 := by rw [bp]; exact r.of_external_eq pb.mem
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op4b0d h.wide) 0x4b10 3
    ((budget b).setWidth 64) (pinned4b0d h.wide) ⟨pb.ip,rd⟩ rfl rfl
  obtain ⟨d,pd,gd⟩ := pc.edit (op := op4b10 h.wide) 0x4b13 3
    ((dword c 3 - dword c 12).setWidth 64) (pinned4b10 h.wide) pc.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pd.edit (op := op4b13 h.wide) 0x4b16 12
    ((dword d 3).setWidth 64) (pinned4b13 h.wide) pd.ip rfl rfl
  have x : dword c 3 = budget s := by
    rw [dword,gc,same,setReg,ite_eq_left rfl,BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq]
  have y : dword c 12 = dword s 12 := by rw [dword,gc,gb,ga]; rfl
  have z : dword d 3 = budget s - dword s 12 := by
    rw [dword,gd,x,y,setReg,ite_eq_left rfl,BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq]
  refine ⟨t,pt,by rw [gt,gd,gc,gb,ga]; rfl,?_,?_,?_⟩
  · rw [dword,gt,gd,gc,gb]
    change ((dword a 2).setWidth 64).setWidth 32 = _
    rw [BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq,dword,ga]; rfl
  · rw [dword,gt,z,setReg,ite_eq_left rfl,BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq]
  · intro i ok
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ok
    rw [gt,gd,gc,gb,ga]
    simp only [setReg,ite_eq_right ok.1,ite_eq_right ok.2.1,ite_eq_right ok.2.2.1,ite_eq_right ok.2.2.2]

end

theorem protectedReplyResult : ProtectedReplyResult := by
  intro root s a b key loop raw v h call result
  have back := call.returned result
  have saved := h.saved.kept h.ctx back.above back.kept
  obtain ⟨x,u,ex,ax,eu,pu,gu⟩ := testLength back.here
  have ctx := back.ctx.path pu.forget (congrFun gu 4) (congrFun gu 5)
  have fu := saved.kept back.ctx (fun _ _ => by rw [pu.mem]) (fun i _ => congrFun gu i)
  have stable : Stable s u := by
    intro p range
    rw [pu.mem]
    have stack := h.ctx.stack
    have depth := call.invoked.distance
    refine Eq.trans (result.delta.keep p ?_) (call.invoked.delta.other p (.inl (by omega)))
    intro hit
    have := History.Machine.Footprint.disjoint call.args.depth hit
    omega
  simp only [back.len,List.length_eq_zero_iff] at pu
  refine ⟨back.here,back.len,x,u,?_⟩
  by_cases empty : v.2 = []
  · refine ⟨u,ex,ax,eu,pu.toAt,.nil _,pu.safe,stable,?_⟩
    rw [ite_eq_left empty] at pu ⊢
    exact ⟨_,ctx,pu.toAt,fu.status⟩
  have ok := pu.toAt
  rw [ite_eq_right empty] at ok
  obtain ⟨t,pt,ptr,len,credit,keep⟩ := accountReply ok
    (ctx.localPerm (n := 52) (len := 4) (by decide)).1
  have valid : dword u 12 ≤ budget u := by
    apply BitVec.le_def.mpr
    have := fu.credit; omega
  have cap := fu.limit
  have amount := fu.credit
  have out : Output root t key (updated loop v.1) := by
    refine ⟨ctx.kept pt.forget keep (by decide) (by decide),?_,?_,?_,?_,fu.bound,?_,
      (keep _ (by decide)).trans fu.query,(keep.dword _ (by decide)).trans fu.cap,
      (keep _ (by decide)).trans fu.status⟩
    · rw [credit,BitVec.toNat_sub_of_le valid]; change _ = loop.remaining; omega
    · change loop.remaining ≤ _; omega
    · rw [began,pt.mem,keep _ (by decide)]; exact fu.time
    · rw [turns,pt.mem,keep _ (by decide)]; exact fu.turn
    · rw [flag,pt.mem,keep _ (by decide)]; exact fu.unavailable
  refine ⟨t,ex,ax,eu,pu.toAt,pt.walk,pu.safe.join pt.safe,
    fun p range => by rw [pt.mem]; exact stable p range,?_⟩
  rw [ite_eq_right empty]
  exact ⟨pt.toAt,out,ptr.trans ((congrFun gu 0).trans (back.ptr.trans (ite_eq_right empty))),
    by rw [len,dword,gu]; exact back.len,back.bound,by rw [pt.mem,pu.mem]; exact back.data⟩

theorem replyResult : ReplyResult := by
  intro root s a b key loop raw v h call result
  obtain ⟨atRet,len,x,y,u,test,atTest,jump,atTarget,tail,_,stable,outcome⟩ :=
    protectedReplyResult h call result
  exact ⟨atRet,len,x,y,u,test,atTest,jump,atTarget,tail,stable,outcome⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
