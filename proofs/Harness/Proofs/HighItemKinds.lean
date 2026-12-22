import Harness.Proofs.HighItemFrame
import Harness.Proofs.HighItemOps
import Harness.Proofs.HighItemMoreOps
import Harness.Proofs.HighStrcmpInvoke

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

variable {tab : Table} {f : Fields.Index}

variable [Separate σ] [StackModel σ]

theorem kindCall (exit : HighEpilogue) (cmp : HighStrcmp)
    (p : Parsed s t m 0x3a1d tab seen items f) :
    match (tab.row (f.get 9)).string with
    | none => Reject s
    | some bs => ∃ u, Parsed s u m 0x3a57 tab seen items f ∧
        (dword u 0 = 0 ↔ bs = literal "function_call") ∧ gpr u 13 = gpr t 13 ∧ dword u 14 = dword t 13 &&& 0xfffffdde := by
  have small := p.small 9
  obtain ⟨a,ha,ga⟩ := step3a1d (CertCursor.start (p.site itemFound)) (p.read 188 4 (by decide) (by decide))
  rw [p.wideField 9 188 (by decide) (by decide)] at ga
  have arg : gpr a 0 = BitVec.ofNat 64 (f.get 9) := by rw [ga]; rfl
  obtain ⟨b,hb,gb⟩ := step3a23 ha
  rw [arg,show (0 : Word) = 0#64 from rfl,rowAddress] at gb
  have pb := p.later hb (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)
  have loc : gpr b 12 + (gpr b 0 <<< (2 : Nat)) + 0 = cell (f.get 9) 0 := by
    rw [pb.rows,gb]; rfl
  obtain ⟨c,hc,gc,fc⟩ := step3a27 (CertCursor.start (pb.site itemFound)) (by
    rw [loc]; exact pb.loaded.read (cell_area small (by decide)))
  obtain ⟨d,hd,gd⟩ := step3a2c hc
  rw [fc,loc] at hd
  have pd := pb.later hd (by rw [gd,gc]) (by rw [gd,gc]) (by rw [gd,gc]) (by rw [gd,gc]) (by rw [gd,gc])
  have str := pb.table.string _ (p.below 9)
  generalize (tab.row (f.get 9)).string = val at str ⊢
  cases str with
  | other ne =>
    rw [beq_eq_false_iff_ne.mpr ne] at pd
    exact rejectProjection exit pd.toChecked pd.zero
  | string kind data =>
    rw [show memLoad _ _ 32 = _ from kind,show BitVec.ofNat 32 3 = (3 : BitVec 32) from rfl,
      beq_self_eq_true] at pd
    have ok : Parsed s d m 0x3a32 tab seen items f := pd
    obtain ⟨y,hy,gy⟩ := step3a32 (CertCursor.start (ok.site itemFound))
    obtain ⟨z,hz,gz⟩ := step3a35 hy
    have bits : dword d 13 = dword t 13 := by rw [dword,gd,gc,gb,ga]; rfl
    have copied : dword y 14 = dword t 13 := by rw [dword,gy,bits]; exact low32 _
    rw [copied] at gz
    have q := ok.later hz (by rw [gz,gy]; rfl) (by rw [gz,gy]; rfl) (by rw [gz,gy]; rfl) (by rw [gz,gy]; rfl) (by rw [gz,gy]; rfl)
    have off : gpr z 12 + (gpr z 0 <<< (2 : Nat)) + 12 = cell (f.get 9) 12 := by
      rw [q.rows,gz,gy,gd,gc,gb]; rfl
    obtain ⟨l,hl,field,src⟩ := data.source
    obtain ⟨e,he,ge⟩ := step3a3c (CertCursor.start (q.site itemFound)) (by
      rw [off]; exact q.loaded.read (cell_area small (by decide)))
    rw [off,hz.mem,hd.mem,show memLoad _ _ 32 = _ from field,u32_widen (by omega)] at ge
    obtain ⟨r,hr,gr⟩ := step3a41 he
    obtain ⟨g,hg,gg⟩ := step3a48 hr
    have ptr : gpr r 7 + gpr r 0 = bump decoded l := by rw [BitVec.add_comm,gr,ge]; rfl
    rw [ptr] at gg
    obtain ⟨h,hh,gh⟩ := step3a4b hg
    have ph := q.later hh (by rw [gh,gg,gr,ge]; rfl) (by rw [gh,gg,gr,ge]; rfl) (by rw [gh,gg,gr,ge]; rfl) (by rw [gh,gg,gr,ge]; rfl) (by rw [gh,gg,gr,ge]; rfl)
    obtain ⟨w,hw,callStep⟩ := step3a52 (ph.site itemFound) ph.pushRoom
    have inv := ph.invoke p.ro hw (Nat.lt_of_lt_of_le (by decide) p.wide)
    obtain ⟨u,x,back,ch,eq,walk⟩ := inv.certStrcmp cmp callStep (by rw [hh.mem,hz.mem,hd.mem,gh,gg]; exact src)
      Projection.kindCallName (by rw [gh]; rfl)
    exact ⟨u,ph.spills back ch (by decide) walk,eq,
      by rw [back.saved 13 (by decide),gh,gg,gr,ge,gz,gy,gd,gc,gb,ga]; rfl,
      by rw [dword,back.saved 14 (by decide),gh,gg,gr,ge,gz]; exact low32 _⟩

theorem kindMessage (exit : HighEpilogue) (cmp : HighStrcmp)
    (p : Parsed s t m 0x3a5f tab seen items f) :
    match (tab.row (f.get 9)).string with
    | none => Reject s
    | some bs => ∃ u, Parsed s u m 0x3a8f tab seen items f ∧
        (dword u 0 = 0 ↔ bs = literal "message") ∧ gpr u 13 = gpr t 13 ∧ gpr u 14 = gpr t 14 := by
  have small := p.small 9
  obtain ⟨a,ha,ga⟩ := step3a5f (CertCursor.start (p.site itemFound)) (p.read 188 4 (by decide) (by decide))
  rw [p.wideField 9 188 (by decide) (by decide)] at ga
  have arg : gpr a 0 = BitVec.ofNat 64 (f.get 9) := by rw [ga]; rfl
  obtain ⟨b,hb,gb⟩ := step3a65 ha
  rw [arg,show (0 : Word) = 0#64 from rfl,rowAddress] at gb
  have pb := p.later hb (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)
  have loc : gpr b 12 + (gpr b 0 <<< (2 : Nat)) + 0 = cell (f.get 9) 0 := by
    rw [pb.rows,gb]; rfl
  obtain ⟨c,hc,gc,fc⟩ := step3a69 (CertCursor.start (pb.site itemFound)) (by
    rw [loc]; exact pb.loaded.read (cell_area small (by decide)))
  obtain ⟨d,hd,gd⟩ := step3a6e hc
  rw [fc,loc] at hd
  have pd := pb.later hd (by rw [gd,gc]) (by rw [gd,gc]) (by rw [gd,gc]) (by rw [gd,gc]) (by rw [gd,gc])
  have str := pb.table.string _ (p.below 9)
  generalize (tab.row (f.get 9)).string = val at str ⊢
  cases str with
  | other ne =>
    rw [beq_eq_false_iff_ne.mpr ne] at pd
    exact rejectProjection exit pd.toChecked pd.zero
  | string kind data =>
    rw [show memLoad _ _ 32 = _ from kind,show BitVec.ofNat 32 3 = (3 : BitVec 32) from rfl,
      beq_self_eq_true] at pd
    have ok : Parsed s d m 0x3a74 tab seen items f := pd
    have q := ok
    have off : gpr d 12 + (gpr d 0 <<< (2 : Nat)) + 12 = cell (f.get 9) 12 := by
      rw [q.rows,gd,gc,gb]; rfl
    obtain ⟨l,hl,field,src⟩ := data.source
    obtain ⟨e,he,ge⟩ := step3a74 (CertCursor.start (q.site itemFound)) (by
      rw [off]; exact q.loaded.read (cell_area small (by decide)))
    rw [off,hd.mem,show memLoad _ _ 32 = _ from field,u32_widen (by omega)] at ge
    obtain ⟨r,hr,gr⟩ := step3a79 he
    obtain ⟨g,hg,gg⟩ := step3a80 hr
    have ptr : gpr r 7 + gpr r 0 = bump decoded l := by rw [BitVec.add_comm,gr,ge]; rfl
    rw [ptr] at gg
    obtain ⟨h,hh,gh⟩ := step3a83 hg
    have ph := q.later hh (by rw [gh,gg,gr,ge]; rfl) (by rw [gh,gg,gr,ge]; rfl) (by rw [gh,gg,gr,ge]; rfl) (by rw [gh,gg,gr,ge]; rfl) (by rw [gh,gg,gr,ge]; rfl)
    obtain ⟨w,hw,callStep⟩ := step3a8a (ph.site itemFound) ph.pushRoom
    have inv := ph.invoke p.ro hw (Nat.lt_of_lt_of_le (by decide) p.wide)
    obtain ⟨u,x,back,ch,eq,walk⟩ := inv.certStrcmp cmp callStep (by rw [hh.mem,hd.mem,gh,gg]; exact src)
      Projection.kindMessageName (by rw [gh]; rfl)
    exact ⟨u,ph.spills back ch (by decide) walk,eq,
      by rw [back.saved 13 (by decide),gh,gg,gr,ge,gd,gc,gb,ga]; rfl,
      by rw [back.saved 14 (by decide),gh,gg,gr,ge,gd,gc,gb,ga]; rfl⟩

theorem kindReasoning (exit : HighEpilogue) (cmp : HighStrcmp)
    (p : Parsed s t m 0x3a97 tab seen items f) :
    match (tab.row (f.get 9)).string with
    | none => Reject s
    | some bs => ∃ u, Parsed s u m 0x3ac7 tab seen items f ∧
        (dword u 0 = 0 ↔ bs = literal "reasoning") ∧ gpr u 13 = gpr t 13 ∧ gpr u 14 = gpr t 14 := by
  have small := p.small 9
  obtain ⟨a,ha,ga⟩ := step3a97 (CertCursor.start (p.site itemFound)) (p.read 188 4 (by decide) (by decide))
  rw [p.wideField 9 188 (by decide) (by decide)] at ga
  have arg : gpr a 0 = BitVec.ofNat 64 (f.get 9) := by rw [ga]; rfl
  obtain ⟨b,hb,gb⟩ := step3a9d ha
  rw [arg,show (0 : Word) = 0#64 from rfl,rowAddress] at gb
  have pb := p.later hb (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)
  have loc : gpr b 12 + (gpr b 0 <<< (2 : Nat)) + 0 = cell (f.get 9) 0 := by
    rw [pb.rows,gb]; rfl
  obtain ⟨c,hc,gc,fc⟩ := step3aa1 (CertCursor.start (pb.site itemFound)) (by
    rw [loc]; exact pb.loaded.read (cell_area small (by decide)))
  obtain ⟨d,hd,gd⟩ := step3aa6 hc
  rw [fc,loc] at hd
  have pd := pb.later hd (by rw [gd,gc]) (by rw [gd,gc]) (by rw [gd,gc]) (by rw [gd,gc]) (by rw [gd,gc])
  have str := pb.table.string _ (p.below 9)
  generalize (tab.row (f.get 9)).string = val at str ⊢
  cases str with
  | other ne =>
    rw [beq_eq_false_iff_ne.mpr ne] at pd
    exact rejectProjection exit pd.toChecked pd.zero
  | string kind data =>
    rw [show memLoad _ _ 32 = _ from kind,show BitVec.ofNat 32 3 = (3 : BitVec 32) from rfl,
      beq_self_eq_true] at pd
    have ok : Parsed s d m 0x3aac tab seen items f := pd
    have q := ok
    have off : gpr d 12 + (gpr d 0 <<< (2 : Nat)) + 12 = cell (f.get 9) 12 := by
      rw [q.rows,gd,gc,gb]; rfl
    obtain ⟨l,hl,field,src⟩ := data.source
    obtain ⟨e,he,ge⟩ := step3aac (CertCursor.start (q.site itemFound)) (by
      rw [off]; exact q.loaded.read (cell_area small (by decide)))
    rw [off,hd.mem,show memLoad _ _ 32 = _ from field,u32_widen (by omega)] at ge
    obtain ⟨r,hr,gr⟩ := step3ab1 he
    obtain ⟨g,hg,gg⟩ := step3ab8 hr
    have ptr : gpr r 7 + gpr r 0 = bump decoded l := by rw [BitVec.add_comm,gr,ge]; rfl
    rw [ptr] at gg
    obtain ⟨h,hh,gh⟩ := step3abb hg
    have ph := q.later hh (by rw [gh,gg,gr,ge]; rfl) (by rw [gh,gg,gr,ge]; rfl) (by rw [gh,gg,gr,ge]; rfl) (by rw [gh,gg,gr,ge]; rfl) (by rw [gh,gg,gr,ge]; rfl)
    obtain ⟨w,hw,callStep⟩ := step3ac2 (ph.site itemFound) ph.pushRoom
    have inv := ph.invoke p.ro hw (Nat.lt_of_lt_of_le (by decide) p.wide)
    obtain ⟨u,x,back,ch,eq,walk⟩ := inv.certStrcmp cmp callStep (by rw [hh.mem,hd.mem,gh,gg]; exact src)
      Projection.kindReasoningName (by rw [gh]; rfl)
    exact ⟨u,ph.spills back ch (by decide) walk,eq,
      by rw [back.saved 13 (by decide),gh,gg,gr,ge,gd,gc,gb,ga]; rfl,
      by rw [back.saved 14 (by decide),gh,gg,gr,ge,gd,gc,gb,ga]; rfl⟩

theorem assistantRole (exit : HighEpilogue) (cmp : HighStrcmp)
    (p : Parsed s t m 0x3d9e tab seen items f) :
    match (tab.row (f.get 10)).string with
    | none => Reject s
    | some bs => ∃ u, Parsed s u m 0x3dce tab seen items f ∧
        (dword u 0 = 0 ↔ bs = literal "assistant") ∧ gpr u 13 = gpr t 13 ∧ gpr u 14 = gpr t 14 := by
  have small := p.small 10
  obtain ⟨a,ha,ga⟩ := step3d9e (CertCursor.start (p.site moreFound)) (p.read 184 4 (by decide) (by decide))
  rw [p.wideField 10 184 (by decide) (by decide)] at ga
  have arg : gpr a 0 = BitVec.ofNat 64 (f.get 10) := by rw [ga]; rfl
  obtain ⟨b,hb,gb⟩ := step3da4 ha
  rw [arg,show (0 : Word) = 0#64 from rfl,rowAddress] at gb
  have pb := p.later hb (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)
  have loc : gpr b 12 + (gpr b 0 <<< (2 : Nat)) + 0 = cell (f.get 10) 0 := by
    rw [pb.rows,gb]; rfl
  obtain ⟨c,hc,gc,fc⟩ := step3da8 (CertCursor.start (pb.site moreFound)) (by
    rw [loc]; exact pb.loaded.read (cell_area small (by decide)))
  obtain ⟨d,hd,gd⟩ := step3dad hc
  rw [fc,loc] at hd
  have pd := pb.later hd (by rw [gd,gc]) (by rw [gd,gc]) (by rw [gd,gc]) (by rw [gd,gc]) (by rw [gd,gc])
  have str := pb.table.string _ (p.below 10)
  generalize (tab.row (f.get 10)).string = val at str ⊢
  cases str with
  | other ne =>
    rw [beq_eq_false_iff_ne.mpr ne] at pd
    exact rejectProjection exit pd.toChecked pd.zero
  | string kind data =>
    rw [show memLoad _ _ 32 = _ from kind,show BitVec.ofNat 32 3 = (3 : BitVec 32) from rfl,
      beq_self_eq_true] at pd
    have ok : Parsed s d m 0x3db3 tab seen items f := pd
    have q := ok
    have off : gpr d 12 + (gpr d 0 <<< (2 : Nat)) + 12 = cell (f.get 10) 12 := by
      rw [q.rows,gd,gc,gb]; rfl
    obtain ⟨l,hl,field,src⟩ := data.source
    obtain ⟨e,he,ge⟩ := step3db3 (CertCursor.start (q.site moreFound)) (by
      rw [off]; exact q.loaded.read (cell_area small (by decide)))
    rw [off,hd.mem,show memLoad _ _ 32 = _ from field,u32_widen (by omega)] at ge
    obtain ⟨r,hr,gr⟩ := step3db8 he
    obtain ⟨g,hg,gg⟩ := step3dbf hr
    have ptr : gpr r 7 + gpr r 0 = bump decoded l := by rw [BitVec.add_comm,gr,ge]; rfl
    rw [ptr] at gg
    obtain ⟨h,hh,gh⟩ := step3dc2 hg
    have ph := q.later hh (by rw [gh,gg,gr,ge]; rfl) (by rw [gh,gg,gr,ge]; rfl) (by rw [gh,gg,gr,ge]; rfl) (by rw [gh,gg,gr,ge]; rfl) (by rw [gh,gg,gr,ge]; rfl)
    obtain ⟨w,hw,callStep⟩ := step3dc9 (ph.site moreFound) ph.pushRoom
    have inv := ph.invoke p.ro hw (Nat.lt_of_lt_of_le (by decide) p.wide)
    obtain ⟨u,x,back,ch,eq,walk⟩ := inv.certStrcmp cmp callStep (by rw [hh.mem,hd.mem,gh,gg]; exact src)
      Projection.assistantRoleName (by rw [gh]; rfl)
    exact ⟨u,ph.spills back ch (by decide) walk,eq,
      by rw [back.saved 13 (by decide),gh,gg,gr,ge,gd,gc,gb,ga]; rfl,
      by rw [back.saved 14 (by decide),gh,gg,gr,ge,gd,gc,gb,ga]; rfl⟩

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.ProjectItem
