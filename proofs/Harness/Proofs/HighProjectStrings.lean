import Harness.Proofs.HighProjectKinds
import Harness.Proofs.HighStrcmpInvoke
import Harness.Proofs.ProcessService.HighRememberInvoke

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Project
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open Transport (CertCursor CertWalk SafeReturn HighStrcmp)
open Projection (RootKept remember completedPin responsePin modelPin rootModel)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u : X86.State σ} {i j k a pc : Nat} {x : Word}
  {raw bs : Bytes} {chunks : List Bytes}

variable {P : Nat → Prop} {c : Region} {n : Nat}
  {seen : List Bytes} {items : List Item} {tab : Table} {f : Fields.Index}
  {cnt : Nat} {total : BitVec 32}

variable [Separate σ] [StackModel σ]

theorem compareCompleted (exit : HighEpilogue) (strcmp : HighStrcmp) (p : ScanRoot s t 0x37c5 tab raw chunks f seen)
    (rows : gpr t 1 = values) (offset : gpr t 0 = rowIndex (f.get 0))
    (text : (tab.row (f.get 0)).string = some bs) :
    if bs = literal "completed" then ∃ u, ScanRoot s u 0x37e7 tab raw chunks f seen
    else Reject s := by
  obtain ⟨l,lt,val,src⟩ := (p.text 0 text).source
  have addr : gpr t 1 + (gpr t 0 <<< (2 : Nat)) + 0xc = cell (f.get 0) 12 := by
    rw [rows,offset]; rfl
  obtain ⟨a,ha,ga⟩ := x37c5 (CertCursor.start (p.site rootFound))
    (p.loaded.read (addr.symm ▸ cell_area (p.index 0) (by decide)))
  unfold field32 at val
  rw [addr,val,u32_widen (by omega)] at ga
  obtain ⟨b,hb,gb⟩ := x37c9 ha
  obtain ⟨c,hc,gc⟩ := x37d0 hb
  obtain ⟨d,hd,gd⟩ := x37d3 hc
  have pd := p.next hd (by
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> (rw [gd,gc,gb,ga] <;> rfl))
  have ptr : gpr d 7 = bump decoded l := by
    rw [gd,gc,gb,ga]
    exact BitVec.add_comm _ _
  have left : CText d.external (gpr d 7) bs := by rw [hd.mem,ptr]; exact src
  obtain ⟨e,w,step⟩ := x37da (pd.site rootFound) pd.pushRoom
  have call := pd.invoke pd.constants w (Nat.lt_of_lt_of_le (by decide) p.wide)
  obtain ⟨g,x,r,ch,eq,cert⟩ := call.certStrcmp strcmp step left completedPin (by rw [gd]; rfl)
  have pg := pd.afterLib r ch cert
  obtain ⟨h,hh,gh,fh⟩ := x37df (CertCursor.start (pg.site rootFound))
  obtain ⟨u,hu,gu⟩ := x37e1 hh
  rw [fh] at hu
  have kept : RootKept g u := fun j _ => congrFun (gu.trans gh) j
  by_cases same : bs = literal "completed"
  · rw [beq_iff_eq.mpr (eq.mpr same)] at hu
    rw [ite_eq_left same]
    exact ⟨u,pg.next hu kept⟩
  rw [beq_eq_false_iff_ne.mpr (mt eq.mp same)] at hu
  rw [ite_eq_right same]
  exact rejectEarlier exit (pg.next hu kept).toChecked

theorem compareResponse (exit : HighEpilogue) (strcmp : HighStrcmp) (p : ScanRoot s t 0x384a tab raw chunks f seen)
    (rows : gpr t 1 = values) (offset : gpr t 0 = rowIndex (f.get 4))
    (text : (tab.row (f.get 4)).string = some bs) :
    if bs = literal "response" then ∃ u, ScanRoot s u 0x386c tab raw chunks f seen
    else Reject s := by
  obtain ⟨l,lt,val,src⟩ := (p.text 4 text).source
  have addr : gpr t 1 + (gpr t 0 <<< (2 : Nat)) + 0xc = cell (f.get 4) 12 := by
    rw [rows,offset]; rfl
  obtain ⟨a,ha,ga⟩ := x384a (CertCursor.start (p.site rootFound))
    (p.loaded.read (addr.symm ▸ cell_area (p.index 4) (by decide)))
  unfold field32 at val
  rw [addr,val,u32_widen (by omega)] at ga
  obtain ⟨b,hb,gb⟩ := x384e ha
  obtain ⟨c,hc,gc⟩ := x3855 hb
  obtain ⟨d,hd,gd⟩ := x3858 hc
  have pd := p.next hd (by
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> (rw [gd,gc,gb,ga] <;> rfl))
  have ptr : gpr d 7 = bump decoded l := by
    rw [gd,gc,gb,ga]
    exact BitVec.add_comm _ _
  have left : CText d.external (gpr d 7) bs := by rw [hd.mem,ptr]; exact src
  obtain ⟨e,w,step⟩ := x385f (pd.site rootFound) pd.pushRoom
  have call := pd.invoke pd.constants w (Nat.lt_of_lt_of_le (by decide) p.wide)
  obtain ⟨g,x,r,ch,eq,cert⟩ := call.certStrcmp strcmp step left responsePin (by rw [gd]; rfl)
  have pg := pd.afterLib r ch cert
  obtain ⟨h,hh,gh,fh⟩ := x3864 (CertCursor.start (pg.site rootFound))
  obtain ⟨u,hu,gu⟩ := x3866 hh
  rw [fh] at hu
  have kept : RootKept g u := fun j _ => congrFun (gu.trans gh) j
  by_cases same : bs = literal "response"
  · rw [beq_iff_eq.mpr (eq.mpr same)] at hu
    rw [ite_eq_left same]
    exact ⟨u,pg.next hu kept⟩
  rw [beq_eq_false_iff_ne.mpr (mt eq.mp same)] at hu
  rw [ite_eq_right same]
  exact rejectEarlier exit (pg.next hu kept).toChecked

theorem compareModel (exit : HighEpilogue) (strcmp : HighStrcmp) (p : ScanRoot s t 0x38e3 tab raw chunks f seen)
    (rows : gpr t 1 = values) (offset : gpr t 0 = rowIndex (f.get 6))
    (text : (tab.row (f.get 6)).string = some bs) :
    if bs = rootModel then ∃ u, ScanRoot s u 0x3904 tab raw chunks f seen ∧ gpr u 1 = values
    else Reject s := by
  obtain ⟨l,lt,val,src⟩ := (p.text 6 text).source
  have addr : gpr t 1 + (gpr t 0 <<< (2 : Nat)) + 0xc = cell (f.get 6) 12 := by
    rw [rows,offset]; rfl
  obtain ⟨a,ha,ga⟩ := x38e3 (CertCursor.start (p.site rootFound))
    (p.loaded.read (addr.symm ▸ cell_area (p.index 6) (by decide)))
  unfold field32 at val
  rw [addr,val,u32_widen (by omega)] at ga
  obtain ⟨b,hb,gb⟩ := x38e7 ha
  obtain ⟨c,hc,gc⟩ := x38ee hb
  obtain ⟨d,hd,gd⟩ := x38f1 hc
  have pd := p.next hd (by
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> (rw [gd,gc,gb,ga] <;> rfl))
  have ptr : gpr d 7 = bump decoded l := by
    rw [gd,gc,gb,ga]
    exact BitVec.add_comm _ _
  have left : CText d.external (gpr d 7) bs := by rw [hd.mem,ptr]; exact src
  obtain ⟨e,w,step⟩ := x38f4 (pd.site rootFound) pd.pushRoom
  have call := pd.invoke pd.constants w (Nat.lt_of_lt_of_le (by decide) p.wide)
  obtain ⟨g,x,r,ch,eq,cert⟩ := call.certStrcmp strcmp step left modelPin (by rw [gd,gc,gb,ga]; exact p.model)
  have pg := pd.afterLib r ch cert
  obtain ⟨m,hm,gm⟩ := x38f9 (CertCursor.start (pg.site rootFound))
  obtain ⟨h,hh,gh,fh⟩ := x38fc hm
  obtain ⟨u,hu,gu⟩ := x38fe hh
  rw [fh,show dword m 0 = dword g 0 by rw [dword,gm]; rfl] at hu
  have kept : RootKept g u := (by
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> (rw [gu,gh,gm] <;> rfl))
  by_cases same : bs = rootModel
  · rw [beq_iff_eq.mpr (eq.mpr same)] at hu
    rw [ite_eq_left same]
    exact ⟨u,pg.next hu kept,by rw [gu,gh,gm]; exact pg.rows⟩
  rw [beq_eq_false_iff_ne.mpr (mt eq.mp same)] at hu
  rw [ite_eq_right same]
  exact rejectEarlier exit (pg.next hu kept).toChecked

theorem rememberRoot (exit : HighEpilogue) (memo : HighRemember) (p : ScanRoot s t 0x386c tab raw chunks f []) :
    match remember tab (f.get 5) [] with
    | none => Reject s
    | some next => ∃ u, ScanRoot s u 0x387f tab raw chunks f next := by
  obtain ⟨a,ha,ga⟩ := x386c (CertCursor.start (p.site rootFound)) (p.read 460 4 (by decide) (by decide))
  have arg : dword a 7 = BitVec.ofNat 32 (f.get 5) := by
    rw [dword,ga]
    exact (congrArg (BitVec.setWidth 32) (p.lookup 5 (by decide))).trans u32_narrow
  have pa := p.next ha (by
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> (rw [ga] <;> rfl))
  obtain ⟨b,w,step⟩ := x3872 (pa.site rootFound) pa.pushRoom
  have call := pa.invoke pa.constants w (Nat.lt_of_lt_of_le (by decide) pa.wide)
  have run := call.certRemember memo step pa.table pa.names arg (pa.below 5)
  cases eq : remember tab (f.get 5) [] with
  | none =>
    rw [eq] at run
    obtain ⟨c,r,ch,cert⟩ := run
    have pc : InReply s c 0x3877 0 := ⟨pa.afterRemember r ch,pa.safe,pa.cert.join cert⟩
    obtain ⟨d,hd,gd,fd⟩ := x3877 (CertCursor.start (pc.site rootFound))
    obtain ⟨u,hu,gu⟩ := x3879 hd
    rw [fd,dword,r.result] at hu
    exact rejectEarlier exit (pc.later hu (by rw [gu,gd]) (by rw [gu,gd]) (by rw [gu,gd]))
  | some next =>
    rw [eq] at run
    obtain ⟨c,r,ch,names,cert⟩ := run
    have pc := pa.afterName r ch names cert
    obtain ⟨d,hd,gd,fd⟩ := x3877 (CertCursor.start (pc.site rootFound))
    obtain ⟨u,hu,gu⟩ := x3879 hd
    rw [fd,dword,r.result] at hu
    exact ⟨u,pc.next hu (fun j _ => congrFun (gu.trans gd) j)⟩

theorem modelLength (exit : HighEpilogue) (p : ScanRoot s t 0x389b tab raw chunks f seen)
    (rows : gpr t 1 = values) (offset : gpr t 0 = rowIndex (f.get 6))
    (text : (tab.row (f.get 6)).string = some bs) :
    if bs ≠ [] ∧ bs.length ≤ 1048576 then ∃ u, ScanRoot s u 0x38cb tab raw chunks f seen
    else Reject s := by
  obtain ⟨l,lt,val,src⟩ := (p.text 6 text).source
  have addr : gpr t 1 + (gpr t 0 <<< (2 : Nat)) + 0xc = cell (f.get 6) 12 := by
    rw [rows,offset]; rfl
  obtain ⟨a,ha,ga⟩ := x389b (CertCursor.start (p.site rootFound))
    (p.loaded.read (addr.symm ▸ cell_area (p.index 6) (by decide)))
  unfold field32 at val
  rw [addr,val,u32_widen (by omega)] at ga
  obtain ⟨b,hb,gb⟩ := x389f ha
  have pb := p.next hb (by
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> (rw [gb,ga] <;> rfl))
  have ptr : gpr b 7 + (gpr b 0 <<< (0 : Nat)) + 0 = bump decoded l := by
    rw [gb,ga,BitVec.shiftLeft_zero,show (0 : Word) = 0#64 from rfl,BitVec.add_zero]
    exact BitVec.add_comm _ _
  have area : Area (bump decoded l) 1 := by
    have := src.lo
    have := src.hi
    exact .inr (.inr (.inl (by omega)))
  obtain ⟨c,hc,gc,fc⟩ := x38a6 (CertCursor.start (pb.site rootFound)) (pb.loaded.read (ptr.symm ▸ area))
  obtain ⟨d,hd,gd⟩ := x38aa hc
  have kd : RootKept b d := fun j _ => congrFun (gd.trans gc) j
  rw [fc,ptr,hb.mem] at hd
  by_cases empty : bs = []
  · rw [beq_iff_eq.mpr (src.first.mpr empty)] at hd
    rw [ite_eq_right (fun h => h.1 empty)]
    exact rejectEarlier exit (pb.next hd kd).toChecked
  rw [beq_eq_false_iff_ne.mpr (mt src.first.mp empty)] at hd
  have pd := pb.next hd kd
  obtain ⟨e,he,ge⟩ := x38b0 (CertCursor.start (pd.site rootFound))
  obtain ⟨g,hg,gg⟩ := x38b7 he
  have pg := pd.next hg (by
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> (rw [gg,ge] <;> rfl))
  have arg : gpr g 7 = bump decoded l := by
    rw [gg,ge,gd,gc,gb,ga]
    exact BitVec.add_comm _ _
  obtain ⟨h,w,step⟩ := x38ba (pg.site rootFound) pg.pushRoom
  have call := pg.invoke pg.constants w (Nat.lt_of_lt_of_le (by decide) p.wide)
  obtain ⟨m,r,ch,cert⟩ := call.certStrlen (bs := bs) step (by rw [arg,hg.mem,hd.mem,hb.mem]; exact src)
  have pm := pg.afterLib r ch cert
  obtain ⟨o,ho,go,fo⟩ := x38bf (CertCursor.start (pm.site rootFound))
  obtain ⟨u,hu,gu⟩ := x38c5 ho
  have keep : RootKept m u := fun j _ => congrFun (gu.trans go) j
  have := (p.text 6 text).bound
  rw [fo,r.result,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
    show (0x100000 : Word).toNat = 1048576 by rfl] at hu
  by_cases ok : bs.length ≤ 1048576
  · rw [decide_eq_true ok] at hu
    rw [ite_eq_left ⟨empty,ok⟩]
    exact ⟨u,pm.next hu keep⟩
  rw [decide_eq_false ok] at hu
  rw [ite_eq_right (fun h => ok h.2)]
  exact rejectEarlier exit (pm.next hu keep).toChecked

theorem checkCompleted (exit : HighEpilogue) (strcmp : HighStrcmp) (p : ScanRoot s t 0x37ad tab raw chunks f seen) :
    if (tab.row (f.get 0)).string = some (literal "completed") then
      ∃ u, ScanRoot s u 0x37e7 tab raw chunks f seen
    else Reject s := by
  have run := completedKind exit p
  by_cases kind : (tab.row (f.get 0)).kind = 3
  · rw [ite_eq_left kind] at run
    obtain ⟨u,pu,rows,offset⟩ := run
    obtain ⟨bs,text⟩ := (p.isText 0).mp kind
    simp only [text,Option.some.injEq]
    exact compareCompleted exit strcmp pu rows offset text
  rw [ite_eq_right kind] at run
  rw [ite_eq_right (fun eq => kind ((p.isText 0).mpr ⟨_,eq⟩))]
  exact run

theorem checkResponse (exit : HighEpilogue) (strcmp : HighStrcmp) (p : ScanRoot s t 0x3831 tab raw chunks f seen) (rows : gpr t 1 = values) :
    if f.get 4 = 0 ∨ (tab.row (f.get 4)).string = some (literal "response") then
      ∃ u, ScanRoot s u 0x386c tab raw chunks f seen
    else Reject s := by
  have run := responseKind exit p rows
  by_cases z : f.get 4 = 0
  · rw [ite_eq_left z] at run
    rw [ite_eq_left (Or.inl z)]
    obtain ⟨u,pu,_⟩ := run
    exact ⟨u,pu⟩
  rw [ite_eq_right z] at run
  simp only [z,false_or]
  by_cases kind : (tab.row (f.get 4)).kind = 3
  · rw [ite_eq_left kind] at run
    obtain ⟨u,pu,base,offset⟩ := run
    obtain ⟨bs,text⟩ := (p.isText 4).mp kind
    simp only [text,Option.some.injEq]
    exact compareResponse exit strcmp pu base offset text
  rw [ite_eq_right kind] at run
  rw [ite_eq_right (fun eq => kind ((p.isText 4).mpr ⟨_,eq⟩))]
  exact run

theorem checkModel (exit : HighEpilogue) (strcmp : HighStrcmp) (p : ScanRoot s t 0x387f tab raw chunks f seen) :
    if f.get 6 = 0 ∨ ((tab.row (f.get 6)).string = some rootModel ∧
        rootModel ≠ [] ∧ rootModel.length ≤ 1048576) then
      ∃ u, ScanRoot s u 0x3904 tab raw chunks f seen ∧ gpr u 1 = values
    else Reject s := by
  have run := modelKind exit p
  by_cases z : f.get 6 = 0
  · rw [ite_eq_left z] at run
    rw [ite_eq_left (Or.inl z)]
    exact run
  rw [ite_eq_right z] at run
  simp only [z,false_or]
  by_cases kind : (tab.row (f.get 6)).kind = 3
  · rw [ite_eq_left kind] at run
    obtain ⟨u,pu,rows,offset⟩ := run
    obtain ⟨bs,text⟩ := (p.isText 6).mp kind
    simp only [text,Option.some.injEq]
    have len := modelLength exit pu rows offset text
    by_cases ok : bs ≠ [] ∧ bs.length ≤ 1048576
    · rw [ite_eq_left ok] at len
      obtain ⟨a,pa⟩ := len
      have again := modelAgain exit pa
      rw [ite_eq_left kind] at again
      obtain ⟨b,pb,base,idx⟩ := again
      have cmp := compareModel exit strcmp pb base idx text
      by_cases same : bs = rootModel
      · rw [ite_eq_left same] at cmp
        rw [ite_eq_left ⟨same,same ▸ ok⟩]
        exact cmp
      rw [ite_eq_right same] at cmp
      rw [ite_eq_right (fun eq => same eq.1)]
      exact cmp
    rw [ite_eq_right ok] at len
    rw [ite_eq_right (by rintro ⟨rfl,h⟩; exact ok h)]
    exact len
  rw [ite_eq_right kind] at run
  rw [ite_eq_right (fun eq => kind ((p.isText 6).mpr ⟨_,eq.1⟩))]
  exact run

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Project
