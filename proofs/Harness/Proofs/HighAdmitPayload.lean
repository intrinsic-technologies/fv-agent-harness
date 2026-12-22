import Harness.Proofs.HighAdmitChunks

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Admission.Protected
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open ServiceElf.Transport (ProtectedWalk SafeReturn)
open ToolsArgs (slotSP libSpill)
open JobChannel.Controller (word word32 natWord32 widen32 shrink32)

section
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u a b : X86.State σ} {m m' m'' : σ} {x y : Word}
  {P Q : Nat → Prop} {n i j k : Nat} {bs xs ys : Bytes} {c : Region}
variable {r : Routine} {state : History.State} {v : History.State × Bytes} {pc : Nat}
open _root_.JobChannel.Harness
variable {proj body tail : Bytes}
variable {id : Bytes} {edits : List Nat}

theorem Block.payload (h : Block s t u pc edits) (old : Stored s t.external i bs)
    (nine : 9 ∉ edits := by decide) (ten : 10 ∉ edits := by decide) : Stored s u.external i bs := by
  obtain ⟨p,hi,cell,data,size,src,bound⟩ := old
  have atI := actionAddr i hi
  have pos : (actionPtr i + 12).toNat = (actionPtr i).toNat + 12 := addr _ 12 (by omega)
  have sp : Space s 320 := h.space
  unfold Space at sp
  exact ⟨p,hi,h.cell cell (by decide) ten,h.cell data (by decide) nine,
    (h.stackOnly.load _ _ (by omega) (by unfold Below; intros; omega)).trans size,
    src.move h.stackOnly (by unfold Below; intros; omega),bound⟩

variable [StackModel σ] [Separate σ]

theorem quote24be [Helpers] (h : ProtectedGuarded .send code s t 0x24be) (state : History.State)
    (ro : Constants s.external) (v : View t.external (cur s) x xs)
    (store : Stored s t.external i body) :
    (eat xs (quoted body) = none ∧ ProtectedReturns .send s (close state)) ∨
    ∃ u tail, eat xs (quoted body) = some tail ∧ Flow s t u 0x24dc ∧
      View u.external (cur s) (bump x (quoted body).length) tail ∧
      gpr u 12 = gpr t 12 ∧ gpr u 13 = 0 := by
  obtain ⟨p,idx,size,data,len,buf,bound⟩ := store
  have pos := actionAddr i idx
  have readable : Readable (actionPtr i + 12) 4 := by
    have : (actionPtr i + 12).toNat = (actionPtr i).toNat + 12 := addr _ 12 (by omega)
    exact .inl (.inl (by omega))
  unfold Cell at size data
  obtain ⟨a,pa,ga⟩ := at24be (PrivateCursor.start h.toSite)
    (by rw [addr10 h.toWork]; exact slotRead h.toWork 10)
  have addrA : gpr a 0 = actionPtr i + 12 := by rw [ga,addr10 h.toWork,size]; rfl
  obtain ⟨b,pb,gb⟩ := at24c2 pa (by rw [addrA,wordZero]; exact (pa.mem.symm ▸ h.saved.live : Layout a.external).read readable)
  obtain ⟨c,pc,gc⟩ := at24c4 pb
  have hc := (beginFlow h).step pc (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
    (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
  obtain ⟨d,pd,gd⟩ := at24c8 pc (by rw [addr9 hc.toWork]; exact slotRead hc.toWork 9)
  have hd := (beginFlow h).step pd (by rw [gd,gc,gb,ga]; rfl) (by rw [gd,gc,gb,ga]; rfl)
    (by rw [gd,gc,gb,ga]; rfl) (by rw [gd,gc,gb,ga]; rfl)
  have src : gpr d 6 = p := by rw [gd,addr9 hc.toWork,pc.mem,data]; rfl
  have n : dword d 2 = word32 body.length := by
    rw [dword,gd,gc,gb,addrA,wordZero,pa.mem,len]; exact low32 _
  obtain ⟨f,done⟩ := callQuote (raw := body) hd.toProtectedGuarded (at24cc hd.toSite) ro (pd.mem.symm ▸ v)
    (by rw [gd,gc,gb,ga]; exact curAddr h.toWork) (by rw [src,pd.mem]; exact buf)
    (by rw [src]; exact bound) n
  have hf := hd.parse done
  obtain ⟨g,pg,gg⟩ := at24d1 (PrivateCursor.start hf.toSite)
  obtain ⟨j,pj,gj,fj⟩ := at24d4 pg
  obtain ⟨u,pu,gu⟩ := at24d6 pj
  rw [fj,dword,gg,show setReg (gpr f) 13 ((dword f 13 ^^^ dword f 13).setWidth 64) 0 = gpr f 0 from rfl,done.result] at pu
  have hu := hf.step pu (by rw [gu,gj,gg]; rfl) (by rw [gu,gj,gg]; rfl)
    (by rw [gu,gj,gg]; rfl) (by rw [gu,gj,gg]; rfl)
  have zero : gpr u 13 = 0 := by rw [gu,gj,gg,BitVec.xor_self]; rfl
  cases eq : eat xs (quoted body) with
  | none =>
    rw [eq] at hu
    exact .inl ⟨rfl,rejectPtr hu.toProtectedGuarded zero⟩
  | some tail =>
    rw [eq] at hu
    refine .inr ⟨u,tail,rfl,hu,?_,?_,zero⟩
    · rw [pu.mem]
      have rem := done.view
      rw [eq] at rem
      exact hf.tailView rem (eat_iff.mp eq) v
    rw [gu,gj,gg]; change gpr f 12 = _; rw [done.call.saved 12 (by decide),gd,gc,gb,ga]; rfl

theorem quote264a [Helpers] (h : ProtectedGuarded .send code s t 0x264a) (state : History.State)
    (ro : Constants s.external) (v : View t.external (cur s) x xs)
    (store : Stored s t.external i body) :
    (eat xs (quoted body) = none ∧ ProtectedReturns .send s (close state)) ∨
    ∃ u tail, eat xs (quoted body) = some tail ∧ Flow s t u 0x2665 ∧
      View u.external (cur s) (bump x (quoted body).length) tail := by
  obtain ⟨p,idx,size,data,len,buf,bound⟩ := store
  have pos := actionAddr i idx
  have readable : Readable (actionPtr i + 12) 4 := by
    have : (actionPtr i + 12).toNat = (actionPtr i).toNat + 12 := addr _ 12 (by omega)
    exact .inl (.inl (by omega))
  unfold Cell at size data
  obtain ⟨a,pa,ga⟩ := at264a (PrivateCursor.start h.toSite)
    (by rw [addr10 h.toWork]; exact slotRead h.toWork 10)
  have addrA : gpr a 0 = actionPtr i + 12 := by rw [ga,addr10 h.toWork,size]; rfl
  obtain ⟨b,pb,gb⟩ := at264e pa (by rw [addrA,wordZero]; exact (pa.mem.symm ▸ h.saved.live : Layout a.external).read readable)
  obtain ⟨c,pc,gc⟩ := at2650 pb
  have hc := (beginFlow h).step pc (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
    (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
  obtain ⟨d,pd,gd⟩ := at2654 pc (by rw [addr9 hc.toWork]; exact slotRead hc.toWork 9)
  have hd := (beginFlow h).step pd (by rw [gd,gc,gb,ga]; rfl) (by rw [gd,gc,gb,ga]; rfl)
    (by rw [gd,gc,gb,ga]; rfl) (by rw [gd,gc,gb,ga]; rfl)
  have src : gpr d 6 = p := by rw [gd,addr9 hc.toWork,pc.mem,data]; rfl
  have n : dword d 2 = word32 body.length := by
    rw [dword,gd,gc,gb,addrA,wordZero,pa.mem,len]; exact low32 _
  obtain ⟨f,done⟩ := callQuote (raw := body) hd.toProtectedGuarded (at2658 hd.toSite) ro (pd.mem.symm ▸ v)
    (by rw [gd,gc,gb,ga]; exact curAddr h.toWork) (by rw [src,pd.mem]; exact buf)
    (by rw [src]; exact bound) n
  have hf := hd.parse done
  obtain ⟨j,pj,gj,fj⟩ := at265d (PrivateCursor.start hf.toSite)
  obtain ⟨u,pu,gu⟩ := at265f pj
  rw [fj,dword,done.result] at pu
  have hu := hf.sameRegs pu (gu.trans gj)
  cases eq : eat xs (quoted body) with
  | none =>
    rw [eq] at hu
    exact .inl ⟨rfl,reject hu.toProtectedGuarded⟩
  | some tail =>
    rw [eq] at hu
    refine .inr ⟨u,tail,rfl,hu,?_⟩
    · rw [pu.mem]
      have rem := done.view
      rw [eq] at rem
      exact hf.tailView rem (eat_iff.mp eq) v

theorem quote26ce [Helpers] (h : ProtectedGuarded .send code s t 0x26ce) (state : History.State)
    (ro : Constants s.external) (v : View t.external (cur s) x xs)
    (rec : Identity t.external i id) (size : Cell s t.external 14 (idPtr i))
    (data : Cell s t.external 13 (idPtr i + 1)) :
    (eat xs (quoted id) = none ∧ ProtectedReturns .send s (close state)) ∨
    ∃ u tail, eat xs (quoted id) = some tail ∧ Flow s t u 0x26ea ∧
      View u.external (cur s) (bump x (quoted id).length) tail := by
  have pos := idAddr i rec.index
  have hi := rec.index
  have count := rec.size
  have bound : (idPtr i + 1).toNat + id.length ≤ 0x1008a7744 := by
    have : (idPtr i + 1).toNat = (idPtr i).toNat + 1 := addr _ 1 (by omega)
    omega
  have buf := rec.buffer
  have len := rec.len
  have readable : Readable (idPtr i) 1 := .inl (.inl (by omega))
  unfold Cell at size data
  obtain ⟨a,pa,ga⟩ := at26ce (PrivateCursor.start h.toSite)
    (by rw [addr14 h.toWork]; exact slotRead h.toWork 14)
  have addrA : gpr a 0 = idPtr i := by rw [ga,addr14 h.toWork,size]; rfl
  obtain ⟨b,pb,gb⟩ := at26d2 pa (by rw [addrA,wordZero]; exact (pa.mem.symm ▸ h.saved.live : Layout a.external).read readable)
  obtain ⟨c,pc,gc⟩ := at26d5 pb
  have hc := (beginFlow h).step pc (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
    (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
  obtain ⟨d,pd,gd⟩ := at26d9 pc (by rw [addr13 hc.toWork]; exact slotRead hc.toWork 13)
  have hd := (beginFlow h).step pd (by rw [gd,gc,gb,ga]; rfl) (by rw [gd,gc,gb,ga]; rfl)
    (by rw [gd,gc,gb,ga]; rfl) (by rw [gd,gc,gb,ga]; rfl)
  have src : gpr d 6 = idPtr i + 1 := by rw [gd,addr13 hc.toWork,pc.mem,data]; rfl
  have n : dword d 2 = word32 id.length := by
    rw [dword,gd,gc,gb,addrA,wordZero,pa.mem,len]; exact idLen count
  obtain ⟨f,done⟩ := callQuote (raw := id) hd.toProtectedGuarded (at26dd hd.toSite) ro (pd.mem.symm ▸ v)
    (by rw [gd,gc,gb,ga]; exact curAddr h.toWork) (by rw [src,pd.mem]; exact buf)
    (by rw [src]; exact bound) n
  have hf := hd.parse done
  obtain ⟨j,pj,gj,fj⟩ := at26e2 (PrivateCursor.start hf.toSite)
  obtain ⟨u,pu,gu⟩ := at26e4 pj
  rw [fj,dword,done.result] at pu
  have hu := hf.sameRegs pu (gu.trans gj)
  cases eq : eat xs (quoted id) with
  | none =>
    rw [eq] at hu
    exact .inl ⟨rfl,reject hu.toProtectedGuarded⟩
  | some tail =>
    rw [eq] at hu
    refine .inr ⟨u,tail,rfl,hu,?_⟩
    · rw [pu.mem]
      have rem := done.view
      rw [eq] at rem
      exact hf.tailView rem (eat_iff.mp eq) v

end

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Admission.Protected
