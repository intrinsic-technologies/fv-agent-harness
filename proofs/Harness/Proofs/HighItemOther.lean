import Harness.Proofs.HighItemKinds
import Harness.Proofs.HighItemParts
import Harness.Proofs.ProcessService.HighLabelInvoke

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

theorem summaryText (exit : HighEpilogue) (parts : Parts.HighParts)
    (p : Parsed s t m 0x3ad7 tab seen items f) :
    match Parts.parts tab false (literal "summary_text") (f.get 12) items with
    | none => Reject s
    | some out => ∃ u, Parsed s u m 0x3af3 tab seen out f := by
  obtain ⟨b,hb,gb⟩ := step3ad7 (CertCursor.start (p.site itemFound)) (p.read 176 4 (by decide) (by decide))
  rw [p.field 12 176 (by decide) (by decide)] at gb
  obtain ⟨c,hc,gc⟩ := step3add hb
  obtain ⟨d,hd,gd⟩ := step3ae4 hc
  rw [BitVec.xor_self] at gd
  have pd := p.later hd (by rw [gd,gc,gb]; rfl) (by rw [gd,gc,gb]; rfl) (by rw [gd,gc,gb]; rfl) (by rw [gd,gc,gb]; rfl) (by rw [gd,gc,gb]; rfl)
  obtain ⟨e,w,callStep⟩ := step3ae6 (pd.site itemFound) pd.pushRoom
  have res := pd.callParts (mode := false) parts w callStep (Nat.lt_of_lt_of_le (by decide) p.wide) (p.below 12)
    (by rw [dword,gd,gc,gb]; exact low32 _) Parts.summaryText (by rw [gd,gc]; rfl) (by rw [gd]; rfl)
  cases eq : Parts.parts tab false (literal "summary_text") (f.get 12) items with
  | none =>
    rw [eq] at res
    obtain ⟨z,pz,zero,no⟩ := res
    obtain ⟨y,hy,gy,fy⟩ := step3aeb (CertCursor.start (pz.site itemFound))
    obtain ⟨u,hu,gu⟩ := step3aed hy
    rw [fy,no,beq_self_eq_true] at hu
    exact rejectProjection exit (pz.later hu (by rw [gu,gy]) (by rw [gu,gy]) (by rw [gu,gy])) (by rw [dword,gu,gy]; exact zero)
  | some out =>
    rw [eq] at res
    obtain ⟨z,pz,yes⟩ := res
    obtain ⟨y,hy,gy,fy⟩ := step3aeb (CertCursor.start (pz.site itemFound))
    obtain ⟨u,hu,gu⟩ := step3aed hy
    rw [fy,yes] at hu
    exact ⟨u,pz.later hu (by rw [gu,gy]) (by rw [gu,gy]) (by rw [gu,gy]) (by rw [gu,gy]) (by rw [gu,gy])⟩

theorem reasoningText (exit : HighEpilogue) (parts : Parts.HighParts)
    (p : Parsed s t m 0x3af3 tab seen items f) :
    match Parts.parts tab false (literal "reasoning_text") (f.get 11) items with
    | none => Reject s
    | some out => ∃ u, Parsed s u m 0x3b0f tab seen out f := by
  obtain ⟨b,hb,gb⟩ := step3af3 (CertCursor.start (p.site itemFound)) (p.read 180 4 (by decide) (by decide))
  rw [p.field 11 180 (by decide) (by decide)] at gb
  obtain ⟨c,hc,gc⟩ := step3af9 hb
  obtain ⟨d,hd,gd⟩ := step3b00 hc
  rw [BitVec.xor_self] at gd
  have pd := p.later hd (by rw [gd,gc,gb]; rfl) (by rw [gd,gc,gb]; rfl) (by rw [gd,gc,gb]; rfl) (by rw [gd,gc,gb]; rfl) (by rw [gd,gc,gb]; rfl)
  obtain ⟨e,w,callStep⟩ := step3b02 (pd.site itemFound) pd.pushRoom
  have res := pd.callParts (mode := false) parts w callStep (Nat.lt_of_lt_of_le (by decide) p.wide) (p.below 11)
    (by rw [dword,gd,gc,gb]; exact low32 _) Parts.reasoningText (by rw [gd,gc]; rfl) (by rw [gd]; rfl)
  cases eq : Parts.parts tab false (literal "reasoning_text") (f.get 11) items with
  | none =>
    rw [eq] at res
    obtain ⟨z,pz,zero,no⟩ := res
    obtain ⟨y,hy,gy,fy⟩ := step3b07 (CertCursor.start (pz.site itemFound))
    obtain ⟨u,hu,gu⟩ := step3b09 hy
    rw [fy,no,beq_self_eq_true] at hu
    exact rejectProjection exit (pz.later hu (by rw [gu,gy]) (by rw [gu,gy]) (by rw [gu,gy])) (by rw [dword,gu,gy]; exact zero)
  | some out =>
    rw [eq] at res
    obtain ⟨z,pz,yes⟩ := res
    obtain ⟨y,hy,gy,fy⟩ := step3b07 (CertCursor.start (pz.site itemFound))
    obtain ⟨u,hu,gu⟩ := step3b09 hy
    rw [fy,yes] at hu
    exact ⟨u,pz.later hu (by rw [gu,gy]) (by rw [gu,gy]) (by rw [gu,gy]) (by rw [gu,gy]) (by rw [gu,gy])⟩

theorem checkLabel (exit : HighEpilogue) (label : HighLabel)
    (p : Parsed s t m 0x3b0f tab seen items f) :
    if Parts.textValid true (tab.row (f.get 13)).string then ItemResult s m tab (some (seen,items))
    else Reject s := by
  obtain ⟨b,hb,gb⟩ := step3b0f (CertCursor.start (p.site itemFound)) (p.read 172 4 (by decide) (by decide))
  rw [p.field 13 172 (by decide) (by decide)] at gb
  obtain ⟨c,hc,gc⟩ := step3b15 hb
  obtain ⟨d,hd,gd⟩ := step3b1a hc
  rw [BitVec.xor_self] at gd
  have pd := p.later hd (by rw [gd,gc,gb]; rfl) (by rw [gd,gc,gb]; rfl) (by rw [gd,gc,gb]; rfl) (by rw [gd,gc,gb]; rfl) (by rw [gd,gc,gb]; rfl)
  obtain ⟨e,w,callStep⟩ := step3b1c (pd.site itemFound) pd.pushRoom
  have inv := pd.invoke p.ro w (Nat.lt_of_lt_of_le (by decide) p.wide)
  obtain ⟨r,back,ch,walk⟩ := inv.certLabel label callStep (by rw [dword,gd,gc,gb]; exact low32 _) (p.small 13)
    (pd.table.string _ (p.below 13))
  have cap : (dword d 6).toNat = 1048576 := by rw [dword,gd,gc]; rfl
  have flag : dword d 2 = Parts.allowEmpty true := by rw [dword,gd]; rfl
  rw [cap,flag] at back
  have pr := pd.spills back ch (by decide) walk
  obtain ⟨u,hu,gu⟩ := step3b21 (CertCursor.start (pr.site itemFound))
  have pu := pr.later hu (by rw [gu]) (by rw [gu]) (by rw [gu]) (by rw [gu]) (by rw [gu])
  have bit : (dword u 0 == 0) = !Parts.textValid true (tab.row (f.get 13)).string := by
    rw [dword,gu,back.result,Parts.validLabel]
  cases test : Parts.textValid true (tab.row (f.get 13)).string with
  | false =>
    rw [test] at bit
    exact failItem exit ⟨pu.toChecked,pu.zero,beq_iff_eq.mp bit⟩
  | true =>
    rw [test] at bit
    exact passItem pu.toAt pu.changes bit

theorem normalize (p : InReply s t 0x3def 0) (zero : dword t 15 = 0) :
    ∃ u, InReply s u 0x3e36 0 ∧ u.external = t.external ∧
      dword u 15 = 0 ∧ gpr u 12 = gpr t 12 ∧
      dword u 0 = (if dword t 0 == 0 then 0 else 1) := by
  obtain ⟨b,hb,gb⟩ := step3def (CertCursor.start (p.site moreFound))
  obtain ⟨c,hc,gc⟩ := step3df1 hb
  rw [BitVec.xor_self] at gc
  obtain ⟨d,hd,gd,fd⟩ := step3df3 hc
  obtain ⟨e,he,ge⟩ := step3df5 hd
  have bit : dword c 1 = dword t 0 := by rw [dword,gc,gb]; exact low32 _
  rw [fd,bit] at ge
  obtain ⟨u,hu,gu⟩ := step3df8 he
  refine ⟨u,p.later hu (by rw [gu,ge,gd,gc,gb]; rfl) (by rw [gu,ge,gd,gc,gb]; rfl) (by rw [gu,ge,gd,gc,gb]; rfl),hu.mem,
    by rw [dword,gu,ge,gd,gc,gb]; exact zero,by rw [gu,ge,gd,gc,gb]; rfl,?_⟩
  rw [dword,gu,ge,gd,gc]
  change (mergeGPR 8 (if !(dword t 0 == 0) then 1 else 0) 0).setWidth 32 = _
  cases (dword t 0 == 0) <;> decide +kernel

theorem messageParts (exit : HighEpilogue) (parts : Parts.HighParts)
    (p : Parsed s t m 0x3dd6 tab seen items f) :
    ItemResult s m tab (do
      let out ← Parts.parts tab true (literal "output_text") (f.get 11) items
      return (seen,out)) := by
  obtain ⟨b,hb,gb⟩ := step3dd6 (CertCursor.start (p.site moreFound)) (p.read 180 4 (by decide) (by decide))
  rw [p.field 11 180 (by decide) (by decide)] at gb
  obtain ⟨c,hc,gc⟩ := step3ddc hb
  obtain ⟨d,hd,gd⟩ := step3de3 hc
  have pd := p.later hd (by rw [gd,gc,gb]; rfl) (by rw [gd,gc,gb]; rfl) (by rw [gd,gc,gb]; rfl) (by rw [gd,gc,gb]; rfl) (by rw [gd,gc,gb]; rfl)
  obtain ⟨e,w,callStep⟩ := step3dea (pd.site moreFound) pd.pushRoom
  have res := pd.callParts (mode := true) parts w callStep (Nat.lt_of_lt_of_le (by decide) p.wide) (p.below 11)
    (by rw [dword,gd,gc,gb]; exact low32 _) Parts.outputText (by rw [gd,gc]; rfl)
    (by rw [gd]; change gpr c 5 + (-480#64) = frameAt s 480
        have pc := p.later hc (by rw [gc,gb]; rfl) (by rw [gc,gb]; rfl) (by rw [gc,gb]; rfl) (by rw [gc,gb]; rfl) (by rw [gc,gb]; rfl)
        rw [pc.bp]; rfl)
  cases eq : Parts.parts tab true (literal "output_text") (f.get 11) items with
  | none =>
    rw [eq] at res
    obtain ⟨z,pz,zero,no⟩ := res
    obtain ⟨u,q,_,zero',_,ret⟩ := normalize pz zero
    rw [no,beq_self_eq_true] at ret
    exact failItem exit ⟨q,zero',ret⟩
  | some out =>
    rw [eq] at res
    obtain ⟨z,pz,yes⟩ := res
    obtain ⟨u,q,mem,zero,row,ret⟩ := normalize pz.toChecked pz.zero
    rw [yes] at ret
    have pu : At s u 0x3e36 tab seen out :=
      ⟨q,row.trans pz.rows,zero,mem.symm ▸ pz.table,mem.symm ▸ pz.names,mem.symm ▸ pz.batch,pz.ro⟩
    exact passItem pu (by rw [mem]; exact pz.changes) (by rw [ret]; rfl)

theorem messageRole (exit : HighEpilogue) (cmp : HighStrcmp) (parts : Parts.HighParts)
    (p : Parsed s t m 0x3d9e tab seen items f) :
    ItemResult s m tab (do
      guard ((tab.row (f.get 10)).string = some (literal "assistant"))
      let out ← Parts.parts tab true (literal "output_text") (f.get 11) items
      return (seen,out)) := by
  have run := assistantRole exit cmp p
  cases e : (tab.row (f.get 10)).string with
  | none => rw [e] at run; exact run
  | some bs =>
    rw [e] at run
    obtain ⟨r,pr,eq,_,_⟩ := run
    obtain ⟨y,hy,gy,fy⟩ := step3dce (CertCursor.start (pr.site moreFound))
    obtain ⟨u,hu,gu⟩ := step3dd0 hy
    rw [fy] at hu
    have pu := pr.later hu (by rw [gu,gy]) (by rw [gu,gy]) (by rw [gu,gy]) (by rw [gu,gy]) (by rw [gu,gy])
    by_cases same : bs = literal "assistant"
    · rw [eq.mpr same,beq_self_eq_true] at pu
      subst bs
      exact messageParts exit parts pu
    · rw [beq_eq_false_iff_ne.mpr (fun h => same (eq.mp h))] at pu
      simp only [Option.some.injEq,same,guard,ite_false,Option.bind_eq_bind,Option.bind,
        ItemResult]
      exact rejectProjection exit pu.toChecked pu.zero

theorem readReasoning (exit : HighEpilogue) (parts : Parts.HighParts) (label : HighLabel)
    (p : Parsed s t m 0x3ad7 tab seen items f) (mask : f.bits &&& 0xffffc5de = 0) :
    ItemResult s m tab (Projection.reasoning tab f seen items) := by
  unfold Projection.reasoning
  simp only [guard,mask,ite_true,Option.bind_eq_bind,Option.bind,Option.pure_def]
  have r := summaryText exit parts p
  cases e : Parts.parts tab false (literal "summary_text") (f.get 12) items with
  | none => rw [e] at r; exact r
  | some interim =>
    rw [e] at r
    obtain ⟨b,pb⟩ := r
    dsimp only
    have q := reasoningText exit parts pb
    cases eq : Parts.parts tab false (literal "reasoning_text") (f.get 11) interim with
    | none => rw [eq] at q; exact q
    | some out =>
      rw [eq] at q
      obtain ⟨c,pc⟩ := q
      have last := checkLabel exit label pc
      cases test : Parts.textValid true (tab.row (f.get 13)).string <;> rw [test] at last <;> exact last

theorem chooseReasoning (exit : HighEpilogue) (cmp : HighStrcmp) (parts : Parts.HighParts) (label : HighLabel)
    (p : Parsed s t m 0x3a97 tab seen items f) (bits : dword t 13 = f.bits) :
    ItemResult s m tab (if (tab.row (f.get 9)).string = some (literal "reasoning")
      then Projection.reasoning tab f seen items else none) := by
  have run := kindReasoning exit cmp p
  cases e : (tab.row (f.get 9)).string with
  | none => rw [e] at run; exact run
  | some bs =>
    rw [e] at run
    obtain ⟨r,pr,eq,keep,_⟩ := run
    obtain ⟨b,hb,gb⟩ := step3ac7 (CertCursor.start (pr.site itemFound))
    have idx : dword r 13 = f.bits := by rw [dword,keep]; exact bits
    rw [idx] at gb
    obtain ⟨c,hc,gc,fc⟩ := step3ace hb
    have flag : dword b 13 = f.bits &&& 0xffffc5de := by rw [dword,gb]; exact low32 _
    have ret : dword b 0 = dword r 0 := by rw [dword,gb]; rfl
    obtain ⟨u,hu,gu⟩ := step3ad1 hc
    rw [fc,flag,ret] at hu
    have pu := pr.later hu (by rw [gu,gc,gb]; rfl) (by rw [gu,gc,gb]; rfl) (by rw [gu,gc,gb]; rfl) (by rw [gu,gc,gb]; rfl) (by rw [gu,gc,gb]; rfl)
    simp only [Option.some.injEq]
    by_cases pass : f.bits &&& 0xffffc5de = 0 ∧ bs = literal "reasoning"
    · rw [pass.1,eq.mpr pass.2] at pu
      rw [ite_eq_left pass.2]
      exact readReasoning exit parts label pu pass.1
    · have ne : (f.bits &&& 0xffffc5de ||| dword r 0) ≠ 0 := by
        intro h
        have both := BitVec.or_eq_zero_iff.mp h
        exact pass ⟨both.1,eq.mp both.2⟩
      rw [beq_eq_false_iff_ne.mpr ne] at pu
      have stop := rejectProjection exit pu.toChecked pu.zero
      split
      · next yes =>
        have bad : ¬ f.bits &&& 0xffffc5de = 0 := fun h => pass ⟨h,yes⟩
        simp only [Projection.reasoning,guard,ite_eq_right bad]
        exact stop
      · exact stop

theorem readMessage (exit : HighEpilogue) (cmp : HighStrcmp) (parts : Parts.HighParts)
    (p : Parsed s t m 0x3d91 tab seen items f)
    (mask : dword t 14 = f.bits &&& 0xfffffdde) : ItemResult s m tab (Projection.message tab f seen items) := by
  obtain ⟨b,hb,gb,fb⟩ := step3d91 (CertCursor.start (p.site moreFound))
  obtain ⟨u,hu,gu⟩ := step3d98 hb
  rw [fb,mask] at hu
  have pu := p.later hu (by rw [gu,gb]) (by rw [gu,gb]) (by rw [gu,gb]) (by rw [gu,gb]) (by rw [gu,gb])
  unfold Projection.message
  by_cases good : f.bits &&& 0xfffffdde = 0xc00
  · rw [good,beq_self_eq_true] at pu
    simp only [guard,ite_eq_left good]
    exact messageRole exit cmp parts pu
  · rw [beq_eq_false_iff_ne.mpr good] at pu
    simp only [guard,ite_eq_right good]
    exact rejectProjection exit pu.toChecked pu.zero

theorem chooseMessage (exit : HighEpilogue) (cmp : HighStrcmp) (parts : Parts.HighParts) (label : HighLabel)
    (p : Parsed s t m 0x3a5f tab seen items f)
    (mask : dword t 14 = f.bits &&& 0xfffffdde) (bits : dword t 13 = f.bits) :
    ItemResult s m tab (if (tab.row (f.get 9)).string = some (literal "message") then
        Projection.message tab f seen items
      else if (tab.row (f.get 9)).string = some (literal "reasoning") then
        Projection.reasoning tab f seen items else none) := by
  have run := kindMessage exit cmp p
  cases e : (tab.row (f.get 9)).string with
  | none => rw [e] at run; exact run
  | some bs =>
    rw [e] at run
    obtain ⟨r,pr,eq,keep,saved⟩ := run
    obtain ⟨b,hb,gb,fb⟩ := step3a8f (CertCursor.start (pr.site itemFound))
    obtain ⟨u,hu,gu⟩ := step3a91 hb
    rw [fb] at hu
    have pu := pr.later hu (by rw [gu,gb]) (by rw [gu,gb]) (by rw [gu,gb]) (by rw [gu,gb]) (by rw [gu,gb])
    by_cases yes : bs = literal "message"
    · rw [eq.mpr yes,beq_self_eq_true] at pu
      rw [ite_eq_left (congrArg some yes)]
      exact readMessage exit cmp parts pu (by rw [dword,gu,gb,saved]; exact mask)
    · rw [beq_eq_false_iff_ne.mpr (fun h => yes (eq.mp h))] at pu
      rw [ite_eq_right (fun h => yes (Option.some.inj h))]
      rw [← e]
      exact chooseReasoning exit cmp parts label pu (by rw [dword,gu,gb,keep]; exact bits)

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.ProjectItem
