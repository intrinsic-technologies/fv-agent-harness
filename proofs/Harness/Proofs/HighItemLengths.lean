import Harness.Proofs.HighItemFrame
import Harness.Proofs.HighItemCallOps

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

open Transport (SafeReturn CertWalk CertCursor CertStep)

variable {tab : Table} {f : Fields.Index}

variable [Separate σ] [StackModel σ]

theorem keySize (exit : HighEpilogue)
    (p : Parsed s t m 0x3b4c tab seen items f)
    (idx : gpr t 14 = rowIndex (f.get 14))
    (key : memLoad t.external (frameAt s 128) 64 = BitVec.ofNat 64 (f.get 14))
    (str : StringRow t.external (f.get 14) bs) :
    if bs ≠ [] ∧ bs.length ≤ 64 then ∃ u, Calling s u m 0x3b8f tab seen items f ∧
      gpr u 14 = rowIndex (f.get 14) ∧ gpr u 13 = BitVec.ofNat 64 (f.get 15)
    else Reject s := by
  have ea : gpr t 12 + (gpr t 14 <<< (2 : Nat)) + 12 = cell (f.get 14) 12 := by
    rw [p.rows,idx]; rfl
  obtain ⟨l,hl,field,text⟩ := str.source
  obtain ⟨b,hb,gb⟩ := step3b4c (CertCursor.start (p.site callFound)) (by
    rw [ea]; exact p.loaded.read (cell_area str.small (by decide)))
  rw [ea,show memLoad _ _ 32 = _ from field,u32_widen (by omega)] at gb
  obtain ⟨c,hc,gc⟩ := step3b51 hb
  have addr : gpr c 7 + gpr c 0 = bump decoded l := by rw [BitVec.add_comm,gc,gb]; rfl
  have loc : gpr c 7 + (gpr c 0 <<< (0 : Nat)) + 0 = bump decoded l := by
    rw [BitVec.shiftLeft_zero,show (0 : Word) = 0#64 from rfl,BitVec.add_zero,addr]
  have pc := p.later hc (by rw [gc,gb]; rfl) (by rw [gc,gb]; rfl) (by rw [gc,gb]; rfl) (by rw [gc,gb]; rfl) (by rw [gc,gb]; rfl)
  have := text.lo
  have := text.hi
  obtain ⟨d,hd,gd,fd⟩ := step3b58 (CertCursor.start (pc.site callFound))
    (by rw [loc]; exact pc.loaded.read (.inr (.inr (.inl (by omega)))))
  obtain ⟨h,hh,gh⟩ := step3b5c hd
  rw [fd,loc,hc.mem] at hh
  by_cases empty : bs = []
  · rw [ite_eq_right (fun h => h.1 empty)]
    rw [text.first.mpr empty,beq_self_eq_true] at hh
    have ph := pc.later hh (by rw [gh,gd]) (by rw [gh,gd]) (by rw [gh,gd]) (by rw [gh,gd]) (by rw [gh,gd])
    exact rejectProjection exit ph.toChecked ph.zero
  rw [beq_eq_false_iff_ne.mpr (fun hz => empty (text.first.mp hz))] at hh
  have ph := pc.later hh (by rw [gh,gd]) (by rw [gh,gd]) (by rw [gh,gd]) (by rw [gh,gd]) (by rw [gh,gd])
  obtain ⟨j,hj,gj⟩ := step3b62 (CertCursor.start (ph.site callFound)) (ph.read 164 4 (by decide) (by decide))
  rw [ph.wideField 15 164 (by decide) (by decide)] at gj
  have pj := ph.later hj (by rw [gj]; rfl) (by rw [gj]; rfl) (by rw [gj]; rfl) (by rw [gj]; rfl) (by rw [gj]; rfl)
  obtain ⟨k,hk,gk⟩ := step3b69 (CertCursor.start (pj.site callFound)) (pj.read 160 4 (by decide) (by decide))
  rw [pj.wideField 16 160 (by decide) (by decide)] at gk
  have pk := pj.later hk (by rw [gk]; rfl) (by rw [gk]; rfl) (by rw [gk]; rfl) (by rw [gk]; rfl) (by rw [gk]; rfl)
  obtain ⟨q,wq⟩ := step3b6f (pk.site callFound) (pk.localWrite 136 (by decide) (by decide))
  obtain ⟨qq,dq,payload⟩ := pk.localPut 136 wq (by rw [pk.bp]; rfl) (by decide) (by decide) (by decide) (by decide)
  have := p.args.depth
  have := p.args.room.2
  have := p.args.localNat 136 (by decide)
  have := p.args.localNat 128 (by decide)
  have pq : Calling s q m 0x3b76 tab seen items f := by
    refine ⟨pk.scratch qq wq dq (by unfold SpanAt; intros; omega),
      (dq.load _ _ (by omega) (by unfold SpanAt; intros; omega)).trans ?_,?_⟩
    · rw [hk.mem,hj.mem,hh.mem,hc.mem]; exact key
    · rw [payload,gk]; rfl
  rw [hk.mem,hj.mem,hh.mem,hc.mem] at dq
  have text' := Projection.moveText text dq (by unfold TableAway SpanAt; intros; omega)
  obtain ⟨r,hr,gr⟩ := step3b76 (CertCursor.start (pq.site callFound))
  obtain ⟨v,hv,gv⟩ := step3b7d hr
  have ptr : gpr r 7 + gpr r 0 = bump decoded l := by
    rw [BitVec.add_comm,gr,wq.regs,gk,gj,gh,gd,gc,gb]; rfl
  rw [ptr] at gv
  have pv := pq.later hv (by rw [gv,gr]; rfl) (by rw [gv,gr]; rfl) (by rw [gv,gr]; rfl) (by rw [gv,gr]; rfl) (by rw [gv,gr]; rfl)
  obtain ⟨w,hw,callStep⟩ := step3b80 (pv.site callFound) pv.pushRoom
  have inv := pv.invoke p.ro hw (Nat.lt_of_lt_of_le (by decide) p.wide)
  obtain ⟨z,ret,ch,walk⟩ := inv.certStrlen callStep (bs := bs) (by rw [hv.mem,gv]; exact text')
  have pz := pv.spills ret ch (by decide) walk
  obtain ⟨y,hy,gy,fy⟩ := step3b85 (CertCursor.start (pz.site callFound))
  obtain ⟨u,hu,gu⟩ := step3b89 hy
  rw [fy,ret.result,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := str.bound; omega),
    show (0x40 : Word).toNat = 64 from rfl] at hu
  have pu := pz.later hu (by rw [gu,gy]) (by rw [gu,gy]) (by rw [gu,gy]) (by rw [gu,gy]) (by rw [gu,gy])
  by_cases fit : bs.length ≤ 64
  · rw [decide_eq_true fit] at pu
    rw [ite_eq_left ⟨empty,fit⟩]
    exact ⟨u,pu,by rw [gu,gy,ret.saved 14 (by decide),gv,gr,wq.regs,gk,gj,gh,gd,gc,gb]; exact idx,
      by rw [gu,gy,ret.saved 13 (by decide),gv,gr,wq.regs,gk,gj]; rfl⟩
  · rw [decide_eq_false fit] at pu
    rw [ite_eq_right (fun h => fit h.2)]
    exact rejectProjection exit pu.toChecked pu.zero

theorem argsSize (exit : HighEpilogue)
    (p : Calling s t m 0x3ba5 tab seen items f)
    (idx : gpr t 0 = rowIndex (f.get 16))
    (prev : gpr t 14 = rowIndex (f.get 14)) (name : gpr t 13 = BitVec.ofNat 64 (f.get 15))
    (str : StringRow t.external (f.get 16) bs) :
    if bs ≠ [] ∧ bs.length ≤ 65536 then ∃ u, Calling s u m 0x3bd6 tab seen items f ∧
      gpr u 14 = rowIndex (f.get 14) ∧ gpr u 13 = BitVec.ofNat 64 (f.get 15)
    else Reject s := by
  have ea : gpr t 12 + (gpr t 0 <<< (2 : Nat)) + 12 = cell (f.get 16) 12 := by
    rw [p.rows,idx]; rfl
  obtain ⟨l,hl,field,text⟩ := str.source
  obtain ⟨b,hb,gb⟩ := step3ba5 (CertCursor.start (p.site callFound)) (by
    rw [ea]; exact p.loaded.read (cell_area str.small (by decide)))
  rw [ea,show memLoad _ _ 32 = _ from field,u32_widen (by omega)] at gb
  obtain ⟨c,hc,gc⟩ := step3baa hb
  have addr : gpr c 7 + gpr c 0 = bump decoded l := by rw [BitVec.add_comm,gc,gb]; rfl
  have loc : gpr c 7 + (gpr c 0 <<< (0 : Nat)) + 0 = bump decoded l := by
    rw [BitVec.shiftLeft_zero,show (0 : Word) = 0#64 from rfl,BitVec.add_zero,addr]
  have pc := p.later hc (by rw [gc,gb]; rfl) (by rw [gc,gb]; rfl) (by rw [gc,gb]; rfl) (by rw [gc,gb]; rfl) (by rw [gc,gb]; rfl)
  have := text.lo
  have := text.hi
  obtain ⟨d,hd,gd,fd⟩ := step3bb1 (CertCursor.start (pc.site callFound))
    (by rw [loc]; exact pc.loaded.read (.inr (.inr (.inl (by omega)))))
  obtain ⟨h,hh,gh⟩ := step3bb5 hd
  rw [fd,loc,hc.mem] at hh
  by_cases empty : bs = []
  · rw [ite_eq_right (fun h => h.1 empty)]
    rw [text.first.mpr empty,beq_self_eq_true] at hh
    have ph := pc.later hh (by rw [gh,gd]) (by rw [gh,gd]) (by rw [gh,gd]) (by rw [gh,gd]) (by rw [gh,gd])
    exact rejectProjection exit ph.toChecked ph.zero
  rw [beq_eq_false_iff_ne.mpr (fun hz => empty (text.first.mp hz))] at hh
  have ph := pc.later hh (by rw [gh,gd]) (by rw [gh,gd]) (by rw [gh,gd]) (by rw [gh,gd]) (by rw [gh,gd])
  have text' : CText h.external (bump decoded l) bs := by rw [hh.mem,hc.mem]; exact text
  obtain ⟨r,hr,gr⟩ := step3bbb (CertCursor.start (ph.site callFound))
  obtain ⟨v,hv,gv⟩ := step3bc2 hr
  have ptr : gpr r 7 + gpr r 0 = bump decoded l := by
    rw [BitVec.add_comm,gr,gh,gd,gc,gb]; rfl
  rw [ptr] at gv
  have pv := ph.later hv (by rw [gv,gr]; rfl) (by rw [gv,gr]; rfl) (by rw [gv,gr]; rfl) (by rw [gv,gr]; rfl) (by rw [gv,gr]; rfl)
  obtain ⟨w,hw,callStep⟩ := step3bc5 (pv.site callFound) pv.pushRoom
  have inv := pv.invoke p.ro hw (Nat.lt_of_lt_of_le (by decide) p.wide)
  obtain ⟨z,ret,ch,walk⟩ := inv.certStrlen callStep (bs := bs) (by rw [hv.mem,gv]; exact text')
  have pz := pv.spills ret ch (by decide) walk
  obtain ⟨y,hy,gy,fy⟩ := step3bca (CertCursor.start (pz.site callFound))
  obtain ⟨u,hu,gu⟩ := step3bd0 hy
  rw [fy,ret.result,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := str.bound; omega),
    show (0x10000 : Word).toNat = 65536 from rfl] at hu
  have pu := pz.later hu (by rw [gu,gy]) (by rw [gu,gy]) (by rw [gu,gy]) (by rw [gu,gy]) (by rw [gu,gy])
  by_cases fit : bs.length ≤ 65536
  · rw [decide_eq_true fit] at pu
    rw [ite_eq_left ⟨empty,fit⟩]
    exact ⟨u,pu,by rw [gu,gy,ret.saved 14 (by decide),gv,gr,gh,gd,gc,gb]; exact prev,
      by rw [gu,gy,ret.saved 13 (by decide),gv,gr,gh,gd,gc,gb]; exact name⟩
  · rw [decide_eq_false fit] at pu
    rw [ite_eq_right (fun h => fit h.2)]
    exact rejectProjection exit pu.toChecked pu.zero

def GoodSize (s : X86.State σ) (m : σ) (pc : Nat) (tab : Table) (seen : List Bytes)
    (items : List Item) (f : Fields.Index) :=
  ∃ u, Calling s u m pc tab seen items f ∧ gpr u 14 = rowIndex (f.get 14) ∧
      gpr u 13 = BitVec.ofNat 64 (f.get 15)

theorem keyCheck (exit : HighEpilogue)
    (p : Parsed s t m 0x3b33 tab seen items f) :
    match (tab.row (f.get 14)).string with
    | none => Reject s
    | some bs => if bs ≠ [] ∧ bs.length ≤ 64 then GoodSize s m 0x3b8f tab seen items f
                 else Reject s := by
  obtain ⟨b,hb,gb⟩ := step3b33 (CertCursor.start (p.site callFound)) (p.read 168 4 (by decide) (by decide))
  rw [p.wideField 14 168 (by decide) (by decide)] at gb
  have pb := p.later hb (by rw [gb]; rfl) (by rw [gb]; rfl) (by rw [gb]; rfl) (by rw [gb]; rfl) (by rw [gb]; rfl)
  obtain ⟨c,wc⟩ := step3b39 (pb.site callFound) (pb.localWrite 128 (by decide) (by decide))
  obtain ⟨qc,dc,key⟩ := pb.localPut 128 wc (by rw [pb.bp]; rfl) (by decide) (by decide) (by decide) (by decide)
  have := p.args.localNat 128 (by decide)
  have := p.args.depth
  have pc := pb.scratch qc wc dc (by unfold SpanAt; intros; omega)
  have idx : gpr c 0 = BitVec.ofNat 64 (f.get 14) := by rw [wc.regs,gb]; rfl
  obtain ⟨d,hd,gd⟩ := step3b3d (CertCursor.start (pc.site callFound))
  rw [idx,show (0 : Word) = 0#64 from rfl,rowAddress] at gd
  have pd := pc.later hd (by rw [gd]; rfl) (by rw [gd]; rfl) (by rw [gd]; rfl) (by rw [gd]; rfl) (by rw [gd]; rfl)
  have loc : gpr d 12 + (gpr d 14 <<< (2 : Nat)) + 0 = cell (f.get 14) 0 := by
    rw [pd.rows,gd]; rfl
  obtain ⟨e,he,ge,fe⟩ := step3b41 (CertCursor.start (pd.site callFound)) (by
    rw [loc]; exact pd.loaded.read (cell_area (p.small 14) (by decide)))
  obtain ⟨u,hu,gu⟩ := step3b46 he
  rw [fe,loc] at hu
  have pu := pd.later hu (by rw [gu,ge]) (by rw [gu,ge]) (by rw [gu,ge]) (by rw [gu,ge]) (by rw [gu,ge])
  have str := pd.table.string _ (p.below 14)
  generalize (tab.row (f.get 14)).string = val at str ⊢
  cases str with
  | other ne =>
    rw [beq_eq_false_iff_ne.mpr ne] at pu
    exact rejectProjection exit pu.toChecked pu.zero
  | string kind data =>
    rw [show memLoad _ _ 32 = _ from kind,show BitVec.ofNat 32 3 = (3 : BitVec 32) from rfl,
      beq_self_eq_true] at pu
    exact keySize exit pu (by rw [gu,ge,gd]; rfl) (by rw [hu.mem,hd.mem,key,gb]; rfl)
      (hu.mem.symm ▸ data)

theorem argsCheck (exit : HighEpilogue)
    (p : Calling s t m 0x3b8f tab seen items f)
    (idx : gpr t 14 = rowIndex (f.get 14)) (name : gpr t 13 = BitVec.ofNat 64 (f.get 15)) :
    match (tab.row (f.get 16)).string with
    | none => Reject s
    | some bs => if bs ≠ [] ∧ bs.length ≤ 65536 then GoodSize s m 0x3bd6 tab seen items f
                 else Reject s := by
  obtain ⟨b,hb,gb⟩ := step3b8f (CertCursor.start (p.site callFound)) (p.read 136 8 (by decide) (by decide))
  have arg : gpr b 0 = BitVec.ofNat 64 (f.get 16) := by
    rw [gb,p.bp]; exact p.payload
  obtain ⟨c,hc,gc⟩ := step3b96 hb
  rw [arg,show (0 : Word) = 0#64 from rfl,rowAddress] at gc
  have pc := p.later hc (by rw [gc,gb]; rfl) (by rw [gc,gb]; rfl) (by rw [gc,gb]; rfl) (by rw [gc,gb]; rfl) (by rw [gc,gb]; rfl)
  have loc : gpr c 12 + (gpr c 0 <<< (2 : Nat)) + 0 = cell (f.get 16) 0 := by
    rw [pc.rows,gc]; rfl
  obtain ⟨d,hd,gd,fd⟩ := step3b9a (CertCursor.start (pc.site callFound)) (by
    rw [loc]; exact pc.loaded.read (cell_area (p.small 16) (by decide)))
  obtain ⟨u,hu,gu⟩ := step3b9f hd
  rw [fd,loc] at hu
  have pu := pc.later hu (by rw [gu,gd]) (by rw [gu,gd]) (by rw [gu,gd]) (by rw [gu,gd]) (by rw [gu,gd])
  have str := pc.table.string _ (p.below 16)
  generalize (tab.row (f.get 16)).string = val at str ⊢
  cases str with
  | other ne =>
    rw [beq_eq_false_iff_ne.mpr ne] at pu
    exact rejectProjection exit pu.toChecked pu.zero
  | string kind data =>
    rw [show memLoad _ _ 32 = _ from kind,show BitVec.ofNat 32 3 = (3 : BitVec 32) from rfl,
      beq_self_eq_true] at pu
    exact argsSize exit pu (by rw [gu,gd,gc]; rfl) (by rw [gu,gd,gc,gb]; exact idx)
      (by rw [gu,gd,gc,gb]; exact name) (hu.mem.symm ▸ data)

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.ProjectItem
