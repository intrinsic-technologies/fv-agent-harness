import Harness.Proofs.HighProjectScan
import Harness.Proofs.HighProjectRootOps
import Harness.Proofs.HighProjectModelOps

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Project
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open Transport (CertCursor CertWalk SafeReturn)
open Projection (RootKept zero64)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u : X86.State σ} {i j k a pc : Nat} {x : Word}
  {raw bs : Bytes} {chunks : List Bytes}

variable {P : Nat → Prop} {c : Region} {n : Nat}
  {seen : List Bytes} {items : List Item} {tab : Table} {f : Fields.Index}
  {cnt : Nat} {total : BitVec 32}

variable [Separate σ] [StackModel σ]

theorem completedKind (exit : HighEpilogue) (p : ScanRoot s t 0x37ad tab raw chunks f seen) :
    if (tab.row (f.get 0)).kind = 3 then
      (∃ u, ScanRoot s u 0x37c5 tab raw chunks f seen ∧ gpr u 1 = values ∧ gpr u 0 = rowIndex (f.get 0))
    else Reject s := by
  obtain ⟨a,ha,ga⟩ := x37ad (CertCursor.start (p.site rootFound))
  have pa := p.next ha (by
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> (rw [ga] <;> rfl))
  have rows : gpr a 1 = values := by rw [ga]; exact p.rows
  obtain ⟨b,hb,gb⟩ := x37b0 (CertCursor.start (pa.site rootFound)) (pa.read 480 4 (by decide) (by decide))
  have v : gpr b 0 = BitVec.ofNat 64 (f.get 0) := by rw [gb]; exact pa.lookup 0 (by decide)
  have small := p.index 0
  have pd := pa.next hb (by
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> (rw [gb] <;> rfl))
  have rowD : gpr b 1 = values := by rw [gb]; exact rows
  have idx := v
  obtain ⟨e,he,ge⟩ := x37b6 (CertCursor.start (pd.site rootFound))
  rw [idx,show (0 : Word) = 0#64 from rfl,rowAddress] at ge
  have pe := pd.next he (by
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> (rw [ge] <;> rfl))
  have rowE : gpr e 1 = values := by rw [ge]; exact rowD
  have offset : gpr e 0 = rowIndex (f.get 0) := by rw [ge]; rfl
  have addr : gpr e 12 + (gpr e 0 <<< (2 : Nat)) + 0 = cell (f.get 0) 0 := by
    rw [pe.rows,offset]; rfl
  obtain ⟨g,hg,gg,fg⟩ := x37ba (CertCursor.start (pe.site rootFound))
    (pe.loaded.read (addr.symm ▸ cell_area small (by decide)))
  obtain ⟨u,hu,gu⟩ := x37bf hg
  have val : memLoad e.external (cell (f.get 0) 0) 32 = BitVec.ofNat 32 (tab.row (f.get 0)).kind :=
    pe.table.tag _ (pe.below 0)
  rw [fg,addr,val,show (3 : BitVec 32) = BitVec.ofNat 32 3 from rfl,
    Fields.beq32 (pe.kind 0) (by decide)] at hu
  have keep : RootKept e u := fun j _ => congrFun (gu.trans gg) j
  by_cases eq : (tab.row (f.get 0)).kind = 3
  · rw [beq_iff_eq.mpr eq] at hu
    rw [ite_eq_left eq]
    exact ⟨u,pe.next hu keep,by rw [gu,gg,rowE],by rw [gu,gg,offset]⟩
  rw [beq_eq_false_iff_ne.mpr eq] at hu
  rw [ite_eq_right eq]
  exact rejectEarlier exit (pe.next hu keep).toChecked

theorem arrayKind (exit : HighEpilogue) (p : ScanRoot s t 0x37e7 tab raw chunks f seen) :
    if (tab.row (f.get 1)).kind = 2 then
      (∃ u, ScanRoot s u 0x37ff tab raw chunks f seen ∧ gpr u 1 = values ∧ gpr u 0 = rowIndex (f.get 1))
    else Reject s := by
  obtain ⟨a,ha,ga⟩ := x37e7 (CertCursor.start (p.site rootFound))
  have pa := p.next ha (by
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> (rw [ga] <;> rfl))
  have rows : gpr a 1 = values := by rw [ga]; exact p.rows
  obtain ⟨b,hb,gb⟩ := x37ea (CertCursor.start (pa.site rootFound)) (pa.read 476 4 (by decide) (by decide))
  have v : gpr b 0 = BitVec.ofNat 64 (f.get 1) := by rw [gb]; exact pa.lookup 1 (by decide)
  have small := p.index 1
  have pd := pa.next hb (by
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> (rw [gb] <;> rfl))
  have rowD : gpr b 1 = values := by rw [gb]; exact rows
  have idx := v
  obtain ⟨e,he,ge⟩ := x37f0 (CertCursor.start (pd.site rootFound))
  rw [idx,show (0 : Word) = 0#64 from rfl,rowAddress] at ge
  have pe := pd.next he (by
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> (rw [ge] <;> rfl))
  have rowE : gpr e 1 = values := by rw [ge]; exact rowD
  have offset : gpr e 0 = rowIndex (f.get 1) := by rw [ge]; rfl
  have addr : gpr e 12 + (gpr e 0 <<< (2 : Nat)) + 0 = cell (f.get 1) 0 := by
    rw [pe.rows,offset]; rfl
  obtain ⟨g,hg,gg,fg⟩ := x37f4 (CertCursor.start (pe.site rootFound))
    (pe.loaded.read (addr.symm ▸ cell_area small (by decide)))
  obtain ⟨u,hu,gu⟩ := x37f9 hg
  have val : memLoad e.external (cell (f.get 1) 0) 32 = BitVec.ofNat 32 (tab.row (f.get 1)).kind :=
    pe.table.tag _ (pe.below 1)
  rw [fg,addr,val,show (2 : BitVec 32) = BitVec.ofNat 32 2 from rfl,
    Fields.beq32 (pe.kind 1) (by decide)] at hu
  have keep : RootKept e u := fun j _ => congrFun (gu.trans gg) j
  by_cases eq : (tab.row (f.get 1)).kind = 2
  · rw [beq_iff_eq.mpr eq] at hu
    rw [ite_eq_left eq]
    exact ⟨u,pe.next hu keep,by rw [gu,gg,rowE],by rw [gu,gg,offset]⟩
  rw [beq_eq_false_iff_ne.mpr eq] at hu
  rw [ite_eq_right eq]
  exact rejectEarlier exit (pe.next hu keep).toChecked

theorem nullTwo (exit : HighEpilogue) (p : ScanRoot s t 0x37ff tab raw chunks f seen)
    (rows : gpr t 1 = values) :
    if (f.get 2 = 0 ∨ (tab.row (f.get 2)).kind = 4) then
      ∃ u, ScanRoot s u 0x3818 tab raw chunks f seen ∧ gpr u 1 = values
    else Reject s := by
  obtain ⟨b,hb,gb⟩ := x37ff (CertCursor.start (p.site rootFound)) (p.read 472 4 (by decide) (by decide))
  have v : gpr b 0 = BitVec.ofNat 64 (f.get 2) := by rw [gb]; exact p.lookup 2 (by decide)
  have small := p.index 2
  obtain ⟨c,hc,gc,fc⟩ := x3805 hb
  obtain ⟨d,hd,gd⟩ := x3808 hc
  have kd : RootKept t d := (by
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> (rw [gd,gc,gb] <;> rfl))
  have rowD : gpr d 1 = values := by rw [gd,gc,gb]; exact rows
  rw [fc,v,zero64 small] at hd
  by_cases z : f.get 2 = 0
  · rw [beq_iff_eq.mpr z] at hd
    rw [ite_eq_left (Or.inl z)]
    exact ⟨d,p.next hd kd,rowD⟩
  rw [beq_eq_false_iff_ne.mpr z] at hd
  simp only [z,false_or]
  have pd := p.next hd kd
  have idx : gpr d 0 = BitVec.ofNat 64 (f.get 2) := by rw [gd,gc,v]
  obtain ⟨e,he,ge⟩ := x380a (CertCursor.start (pd.site rootFound))
  rw [idx,show (0 : Word) = 0#64 from rfl,rowAddress] at ge
  have pe := pd.next he (by
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> (rw [ge] <;> rfl))
  have rowE : gpr e 1 = values := by rw [ge]; exact rowD
  have offset : gpr e 0 = rowIndex (f.get 2) := by rw [ge]; rfl
  have addr : gpr e 1 + (gpr e 0 <<< (2 : Nat)) + 0 = cell (f.get 2) 0 := by
    rw [rowE,offset]; rfl
  obtain ⟨g,hg,gg,fg⟩ := x380e (CertCursor.start (pe.site rootFound))
    (pe.loaded.read (addr.symm ▸ cell_area small (by decide)))
  obtain ⟨u,hu,gu⟩ := x3812 hg
  have val : memLoad e.external (cell (f.get 2) 0) 32 = BitVec.ofNat 32 (tab.row (f.get 2)).kind :=
    pe.table.tag _ (pe.below 2)
  rw [fg,addr,val,show (4 : BitVec 32) = BitVec.ofNat 32 4 from rfl,
    Fields.beq32 (pe.kind 2) (by decide)] at hu
  have keep : RootKept e u := fun j _ => congrFun (gu.trans gg) j
  by_cases eq : (tab.row (f.get 2)).kind = 4
  · rw [beq_iff_eq.mpr eq] at hu
    rw [ite_eq_left eq]
    exact ⟨u,pe.next hu keep,by rw [gu,gg,rowE]⟩
  rw [beq_eq_false_iff_ne.mpr eq] at hu
  rw [ite_eq_right eq]
  exact rejectEarlier exit (pe.next hu keep).toChecked

theorem nullThree (exit : HighEpilogue) (p : ScanRoot s t 0x3818 tab raw chunks f seen)
    (rows : gpr t 1 = values) :
    if (f.get 3 = 0 ∨ (tab.row (f.get 3)).kind = 4) then
      ∃ u, ScanRoot s u 0x3831 tab raw chunks f seen ∧ gpr u 1 = values
    else Reject s := by
  obtain ⟨b,hb,gb⟩ := x3818 (CertCursor.start (p.site rootFound)) (p.read 468 4 (by decide) (by decide))
  have v : gpr b 0 = BitVec.ofNat 64 (f.get 3) := by rw [gb]; exact p.lookup 3 (by decide)
  have small := p.index 3
  obtain ⟨c,hc,gc,fc⟩ := x381e hb
  obtain ⟨d,hd,gd⟩ := x3821 hc
  have kd : RootKept t d := (by
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> (rw [gd,gc,gb] <;> rfl))
  have rowD : gpr d 1 = values := by rw [gd,gc,gb]; exact rows
  rw [fc,v,zero64 small] at hd
  by_cases z : f.get 3 = 0
  · rw [beq_iff_eq.mpr z] at hd
    rw [ite_eq_left (Or.inl z)]
    exact ⟨d,p.next hd kd,rowD⟩
  rw [beq_eq_false_iff_ne.mpr z] at hd
  simp only [z,false_or]
  have pd := p.next hd kd
  have idx : gpr d 0 = BitVec.ofNat 64 (f.get 3) := by rw [gd,gc,v]
  obtain ⟨e,he,ge⟩ := x3823 (CertCursor.start (pd.site rootFound))
  rw [idx,show (0 : Word) = 0#64 from rfl,rowAddress] at ge
  have pe := pd.next he (by
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> (rw [ge] <;> rfl))
  have rowE : gpr e 1 = values := by rw [ge]; exact rowD
  have offset : gpr e 0 = rowIndex (f.get 3) := by rw [ge]; rfl
  have addr : gpr e 1 + (gpr e 0 <<< (2 : Nat)) + 0 = cell (f.get 3) 0 := by
    rw [rowE,offset]; rfl
  obtain ⟨g,hg,gg,fg⟩ := x3827 (CertCursor.start (pe.site rootFound))
    (pe.loaded.read (addr.symm ▸ cell_area small (by decide)))
  obtain ⟨u,hu,gu⟩ := x382b hg
  have val : memLoad e.external (cell (f.get 3) 0) 32 = BitVec.ofNat 32 (tab.row (f.get 3)).kind :=
    pe.table.tag _ (pe.below 3)
  rw [fg,addr,val,show (4 : BitVec 32) = BitVec.ofNat 32 4 from rfl,
    Fields.beq32 (pe.kind 3) (by decide)] at hu
  have keep : RootKept e u := fun j _ => congrFun (gu.trans gg) j
  by_cases eq : (tab.row (f.get 3)).kind = 4
  · rw [beq_iff_eq.mpr eq] at hu
    rw [ite_eq_left eq]
    exact ⟨u,pe.next hu keep,by rw [gu,gg,rowE]⟩
  rw [beq_eq_false_iff_ne.mpr eq] at hu
  rw [ite_eq_right eq]
  exact rejectEarlier exit (pe.next hu keep).toChecked

theorem responseKind (exit : HighEpilogue) (p : ScanRoot s t 0x3831 tab raw chunks f seen)
    (rows : gpr t 1 = values) :
    if f.get 4 = 0 then (∃ u, ScanRoot s u 0x386c tab raw chunks f seen ∧ gpr u 1 = values)
    else if (tab.row (f.get 4)).kind = 3 then (∃ u, ScanRoot s u 0x384a tab raw chunks f seen ∧ gpr u 1 = values ∧ gpr u 0 = rowIndex (f.get 4))
    else Reject s := by
  obtain ⟨b,hb,gb⟩ := x3831 (CertCursor.start (p.site rootFound)) (p.read 464 4 (by decide) (by decide))
  have v : gpr b 0 = BitVec.ofNat 64 (f.get 4) := by rw [gb]; exact p.lookup 4 (by decide)
  have small := p.index 4
  obtain ⟨c,hc,gc,fc⟩ := x3837 hb
  obtain ⟨d,hd,gd⟩ := x383a hc
  have kd : RootKept t d := (by
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> (rw [gd,gc,gb] <;> rfl))
  have rowD : gpr d 1 = values := by rw [gd,gc,gb]; exact rows
  rw [fc,v,zero64 small] at hd
  by_cases z : f.get 4 = 0
  · rw [beq_iff_eq.mpr z] at hd
    rw [ite_eq_left z]
    exact ⟨d,p.next hd kd,rowD⟩
  rw [beq_eq_false_iff_ne.mpr z] at hd
  rw [ite_eq_right z]
  have pd := p.next hd kd
  have idx : gpr d 0 = BitVec.ofNat 64 (f.get 4) := by rw [gd,gc,v]
  obtain ⟨e,he,ge⟩ := x383c (CertCursor.start (pd.site rootFound))
  rw [idx,show (0 : Word) = 0#64 from rfl,rowAddress] at ge
  have pe := pd.next he (by
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> (rw [ge] <;> rfl))
  have rowE : gpr e 1 = values := by rw [ge]; exact rowD
  have offset : gpr e 0 = rowIndex (f.get 4) := by rw [ge]; rfl
  have addr : gpr e 1 + (gpr e 0 <<< (2 : Nat)) + 0 = cell (f.get 4) 0 := by
    rw [rowE,offset]; rfl
  obtain ⟨g,hg,gg,fg⟩ := x3840 (CertCursor.start (pe.site rootFound))
    (pe.loaded.read (addr.symm ▸ cell_area small (by decide)))
  obtain ⟨u,hu,gu⟩ := x3844 hg
  have val : memLoad e.external (cell (f.get 4) 0) 32 = BitVec.ofNat 32 (tab.row (f.get 4)).kind :=
    pe.table.tag _ (pe.below 4)
  rw [fg,addr,val,show (3 : BitVec 32) = BitVec.ofNat 32 3 from rfl,
    Fields.beq32 (pe.kind 4) (by decide)] at hu
  have keep : RootKept e u := fun j _ => congrFun (gu.trans gg) j
  by_cases eq : (tab.row (f.get 4)).kind = 3
  · rw [beq_iff_eq.mpr eq] at hu
    rw [ite_eq_left eq]
    exact ⟨u,pe.next hu keep,by rw [gu,gg,rowE],by rw [gu,gg,offset]⟩
  rw [beq_eq_false_iff_ne.mpr eq] at hu
  rw [ite_eq_right eq]
  exact rejectEarlier exit (pe.next hu keep).toChecked

theorem modelKind (exit : HighEpilogue) (p : ScanRoot s t 0x387f tab raw chunks f seen) :
    if f.get 6 = 0 then (∃ u, ScanRoot s u 0x3904 tab raw chunks f seen ∧ gpr u 1 = values)
    else if (tab.row (f.get 6)).kind = 3 then (∃ u, ScanRoot s u 0x389b tab raw chunks f seen ∧ gpr u 1 = values ∧ gpr u 0 = rowIndex (f.get 6))
    else Reject s := by
  obtain ⟨a,ha,ga⟩ := x387f (CertCursor.start (p.site rootFound))
  have pa := p.next ha (by
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> (rw [ga] <;> rfl))
  have rows : gpr a 1 = values := by rw [ga]; exact p.rows
  obtain ⟨b,hb,gb⟩ := x3882 (CertCursor.start (pa.site rootFound)) (pa.read 456 4 (by decide) (by decide))
  have v : gpr b 0 = BitVec.ofNat 64 (f.get 6) := by rw [gb]; exact pa.lookup 6 (by decide)
  have small := p.index 6
  obtain ⟨c,hc,gc,fc⟩ := x3888 hb
  obtain ⟨d,hd,gd⟩ := x388b hc
  have kd : RootKept a d := (by
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> (rw [gd,gc,gb] <;> rfl))
  have rowD : gpr d 1 = values := by rw [gd,gc,gb]; exact rows
  rw [fc,v,zero64 small] at hd
  by_cases z : f.get 6 = 0
  · rw [beq_iff_eq.mpr z] at hd
    rw [ite_eq_left z]
    exact ⟨d,pa.next hd kd,rowD⟩
  rw [beq_eq_false_iff_ne.mpr z] at hd
  rw [ite_eq_right z]
  have pd := pa.next hd kd
  have idx : gpr d 0 = BitVec.ofNat 64 (f.get 6) := by rw [gd,gc,v]
  obtain ⟨e,he,ge⟩ := x388d (CertCursor.start (pd.site rootFound))
  rw [idx,show (0 : Word) = 0#64 from rfl,rowAddress] at ge
  have pe := pd.next he (by
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> (rw [ge] <;> rfl))
  have rowE : gpr e 1 = values := by rw [ge]; exact rowD
  have offset : gpr e 0 = rowIndex (f.get 6) := by rw [ge]; rfl
  have addr : gpr e 1 + (gpr e 0 <<< (2 : Nat)) + 0 = cell (f.get 6) 0 := by
    rw [rowE,offset]; rfl
  obtain ⟨g,hg,gg,fg⟩ := x3891 (CertCursor.start (pe.site rootFound))
    (pe.loaded.read (addr.symm ▸ cell_area small (by decide)))
  obtain ⟨u,hu,gu⟩ := x3895 hg
  have val : memLoad e.external (cell (f.get 6) 0) 32 = BitVec.ofNat 32 (tab.row (f.get 6)).kind :=
    pe.table.tag _ (pe.below 6)
  rw [fg,addr,val,show (3 : BitVec 32) = BitVec.ofNat 32 3 from rfl,
    Fields.beq32 (pe.kind 6) (by decide)] at hu
  have keep : RootKept e u := fun j _ => congrFun (gu.trans gg) j
  by_cases eq : (tab.row (f.get 6)).kind = 3
  · rw [beq_iff_eq.mpr eq] at hu
    rw [ite_eq_left eq]
    exact ⟨u,pe.next hu keep,by rw [gu,gg,rowE],by rw [gu,gg,offset]⟩
  rw [beq_eq_false_iff_ne.mpr eq] at hu
  rw [ite_eq_right eq]
  exact rejectEarlier exit (pe.next hu keep).toChecked

theorem modelAgain (exit : HighEpilogue) (p : ScanRoot s t 0x38cb tab raw chunks f seen) :
    if (tab.row (f.get 6)).kind = 3 then
      (∃ u, ScanRoot s u 0x38e3 tab raw chunks f seen ∧ gpr u 1 = values ∧ gpr u 0 = rowIndex (f.get 6))
    else Reject s := by
  obtain ⟨a,ha,ga⟩ := x38cb (CertCursor.start (p.site rootFound))
  have pa := p.next ha (by
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> (rw [ga] <;> rfl))
  have rows : gpr a 1 = values := by rw [ga]; exact p.rows
  obtain ⟨b,hb,gb⟩ := x38ce (CertCursor.start (pa.site rootFound)) (pa.read 456 4 (by decide) (by decide))
  have v : gpr b 0 = BitVec.ofNat 64 (f.get 6) := by rw [gb]; exact pa.lookup 6 (by decide)
  have small := p.index 6
  have pd := pa.next hb (by
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> (rw [gb] <;> rfl))
  have rowD : gpr b 1 = values := by rw [gb]; exact rows
  have idx := v
  obtain ⟨e,he,ge⟩ := x38d4 (CertCursor.start (pd.site rootFound))
  rw [idx,show (0 : Word) = 0#64 from rfl,rowAddress] at ge
  have pe := pd.next he (by
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> (rw [ge] <;> rfl))
  have rowE : gpr e 1 = values := by rw [ge]; exact rowD
  have offset : gpr e 0 = rowIndex (f.get 6) := by rw [ge]; rfl
  have addr : gpr e 12 + (gpr e 0 <<< (2 : Nat)) + 0 = cell (f.get 6) 0 := by
    rw [pe.rows,offset]; rfl
  obtain ⟨g,hg,gg,fg⟩ := x38d8 (CertCursor.start (pe.site rootFound))
    (pe.loaded.read (addr.symm ▸ cell_area small (by decide)))
  obtain ⟨u,hu,gu⟩ := x38dd hg
  have val : memLoad e.external (cell (f.get 6) 0) 32 = BitVec.ofNat 32 (tab.row (f.get 6)).kind :=
    pe.table.tag _ (pe.below 6)
  rw [fg,addr,val,show (3 : BitVec 32) = BitVec.ofNat 32 3 from rfl,
    Fields.beq32 (pe.kind 6) (by decide)] at hu
  have keep : RootKept e u := fun j _ => congrFun (gu.trans gg) j
  by_cases eq : (tab.row (f.get 6)).kind = 3
  · rw [beq_iff_eq.mpr eq] at hu
    rw [ite_eq_left eq]
    exact ⟨u,pe.next hu keep,by rw [gu,gg,rowE],by rw [gu,gg,offset]⟩
  rw [beq_eq_false_iff_ne.mpr eq] at hu
  rw [ite_eq_right eq]
  exact rejectEarlier exit (pe.next hu keep).toChecked

theorem objectSeven (exit : HighEpilogue) (p : ScanRoot s t 0x3904 tab raw chunks f seen)
    (rows : gpr t 1 = values) :
    if (f.get 7 = 0 ∨ (tab.row (f.get 7)).kind = 1) then
      ∃ u, ScanRoot s u 0x391d tab raw chunks f seen ∧ gpr u 1 = values
    else Reject s := by
  obtain ⟨b,hb,gb⟩ := x3904 (CertCursor.start (p.site rootFound)) (p.read 452 4 (by decide) (by decide))
  have v : gpr b 0 = BitVec.ofNat 64 (f.get 7) := by rw [gb]; exact p.lookup 7 (by decide)
  have small := p.index 7
  obtain ⟨c,hc,gc,fc⟩ := x390a hb
  obtain ⟨d,hd,gd⟩ := x390d hc
  have kd : RootKept t d := (by
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> (rw [gd,gc,gb] <;> rfl))
  have rowD : gpr d 1 = values := by rw [gd,gc,gb]; exact rows
  rw [fc,v,zero64 small] at hd
  by_cases z : f.get 7 = 0
  · rw [beq_iff_eq.mpr z] at hd
    rw [ite_eq_left (Or.inl z)]
    exact ⟨d,p.next hd kd,rowD⟩
  rw [beq_eq_false_iff_ne.mpr z] at hd
  simp only [z,false_or]
  have pd := p.next hd kd
  have idx : gpr d 0 = BitVec.ofNat 64 (f.get 7) := by rw [gd,gc,v]
  obtain ⟨e,he,ge⟩ := x390f (CertCursor.start (pd.site rootFound))
  rw [idx,show (0 : Word) = 0#64 from rfl,rowAddress] at ge
  have pe := pd.next he (by
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> (rw [ge] <;> rfl))
  have rowE : gpr e 1 = values := by rw [ge]; exact rowD
  have offset : gpr e 0 = rowIndex (f.get 7) := by rw [ge]; rfl
  have addr : gpr e 1 + (gpr e 0 <<< (2 : Nat)) + 0 = cell (f.get 7) 0 := by
    rw [rowE,offset]; rfl
  obtain ⟨g,hg,gg,fg⟩ := x3913 (CertCursor.start (pe.site rootFound))
    (pe.loaded.read (addr.symm ▸ cell_area small (by decide)))
  obtain ⟨u,hu,gu⟩ := x3917 hg
  have val : memLoad e.external (cell (f.get 7) 0) 32 = BitVec.ofNat 32 (tab.row (f.get 7)).kind :=
    pe.table.tag _ (pe.below 7)
  rw [fg,addr,val,show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
    Fields.beq32 (pe.kind 7) (by decide)] at hu
  have keep : RootKept e u := fun j _ => congrFun (gu.trans gg) j
  by_cases eq : (tab.row (f.get 7)).kind = 1
  · rw [beq_iff_eq.mpr eq] at hu
    rw [ite_eq_left eq]
    exact ⟨u,pe.next hu keep,by rw [gu,gg,rowE]⟩
  rw [beq_eq_false_iff_ne.mpr eq] at hu
  rw [ite_eq_right eq]
  exact rejectEarlier exit (pe.next hu keep).toChecked

theorem boolEight (exit : HighEpilogue) (p : ScanRoot s t 0x391d tab raw chunks f seen)
    (rows : gpr t 1 = values) :
    if (f.get 8 = 0 ∨ (tab.row (f.get 8)).kind = 5) then
      ∃ u, ScanRoot s u 0x3936 tab raw chunks f seen ∧ gpr u 1 = values
    else Reject s := by
  obtain ⟨b,hb,gb⟩ := x391d (CertCursor.start (p.site rootFound)) (p.read 448 4 (by decide) (by decide))
  have v : gpr b 0 = BitVec.ofNat 64 (f.get 8) := by rw [gb]; exact p.lookup 8 (by decide)
  have small := p.index 8
  obtain ⟨c,hc,gc,fc⟩ := x3923 hb
  obtain ⟨d,hd,gd⟩ := x3926 hc
  have kd : RootKept t d := (by
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> (rw [gd,gc,gb] <;> rfl))
  have rowD : gpr d 1 = values := by rw [gd,gc,gb]; exact rows
  rw [fc,v,zero64 small] at hd
  by_cases z : f.get 8 = 0
  · rw [beq_iff_eq.mpr z] at hd
    rw [ite_eq_left (Or.inl z)]
    exact ⟨d,p.next hd kd,rowD⟩
  rw [beq_eq_false_iff_ne.mpr z] at hd
  simp only [z,false_or]
  have pd := p.next hd kd
  have idx : gpr d 0 = BitVec.ofNat 64 (f.get 8) := by rw [gd,gc,v]
  obtain ⟨e,he,ge⟩ := x3928 (CertCursor.start (pd.site rootFound))
  rw [idx,show (0 : Word) = 0#64 from rfl,rowAddress] at ge
  have pe := pd.next he (by
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> (rw [ge] <;> rfl))
  have rowE : gpr e 1 = values := by rw [ge]; exact rowD
  have offset : gpr e 0 = rowIndex (f.get 8) := by rw [ge]; rfl
  have addr : gpr e 1 + (gpr e 0 <<< (2 : Nat)) + 0 = cell (f.get 8) 0 := by
    rw [rowE,offset]; rfl
  obtain ⟨g,hg,gg,fg⟩ := x392c (CertCursor.start (pe.site rootFound))
    (pe.loaded.read (addr.symm ▸ cell_area small (by decide)))
  obtain ⟨u,hu,gu⟩ := x3930 hg
  have val : memLoad e.external (cell (f.get 8) 0) 32 = BitVec.ofNat 32 (tab.row (f.get 8)).kind :=
    pe.table.tag _ (pe.below 8)
  rw [fg,addr,val,show (5 : BitVec 32) = BitVec.ofNat 32 5 from rfl,
    Fields.beq32 (pe.kind 8) (by decide)] at hu
  have keep : RootKept e u := fun j _ => congrFun (gu.trans gg) j
  by_cases eq : (tab.row (f.get 8)).kind = 5
  · rw [beq_iff_eq.mpr eq] at hu
    rw [ite_eq_left eq]
    exact ⟨u,pe.next hu keep,by rw [gu,gg,rowE]⟩
  rw [beq_eq_false_iff_ne.mpr eq] at hu
  rw [ite_eq_right eq]
  exact rejectEarlier exit (pe.next hu keep).toChecked

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Project
