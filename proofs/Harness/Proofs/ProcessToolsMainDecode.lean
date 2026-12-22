import Harness.Proofs.ProcessToolsMainValidate

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3200000

namespace JobChannel.HTTPS.Agent.ProcessTools.Main
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open Controller (word natWord ReplyHead)
open ToolsShared ToolsArgs
open ToolsElf (preludeCode preludeFound headerAddr afterHeader)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {s origin : CPU}

private theorem full (ip : Binary.Site ToolsElf.inputCode s 0x180) :
    ∃ t, ToolsTrace.Cursor ToolsElf.inputCode s t 0xde ∧
      gpr t = setReg (gpr s) 9 1 ∧ cond t 8 = false := by
  obtain ⟨a,p,e⟩ := ToolsTrace.exec ip.tracked 0x186
    (mov_r32_imm32_rex_effect_step 0x100000180 0x41 0xb9 (by decide) (by decide) 1)
    (mov_r32_imm32_rex_effect_exact 0x100000180 0x41 0xb9 (by decide) (by decide) 1)
    ip.rip rfl rfl rfl rfl
  have ga : gpr a = setReg (gpr s) 9 1 := by
    refine written (t := a) (s := s) (d := 9) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl
  have one : dword a 9 = 1 := by rw [dword,ga]; rfl
  obtain ⟨b,q,f⟩ := ToolsTrace.exec p 0x189
    (test_r32_r32_rex_effect_step 0x100000186 0x45 0xc9 (by decide) (by decide))
    (test_r32_r32_rex_effect_exact 0x100000186 0x45 0xc9 (by decide) (by decide))
    p.rip rfl rfl rfl rfl
  have gb : gpr b = gpr a :=
    funext fun j => f.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  have z : (CoreTransfer.status b).ZF = ((dword a 9 &&& dword a 9) == 0) := f.flags.2.2.2.1
  have sign : (CoreTransfer.status b).SF = (dword a 9 &&& dword a 9).msb := f.flags.2.2.2.2.1
  have nz : cond b 5 = true := by
    rw [CoreTransfer.cond,condHolds_5,z,BitVec.and_self,one]
    rfl
  obtain ⟨t,r,g⟩ := ToolsTrace.exec q 0xde
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000189)
      (jcc_rel32_effect_step 0x100000189 5 0xffffff4f)
      (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) q.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000189)
      (jcc_rel32_effect_exact 0x100000189 5 0xffffff4f)
      (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) q.wide⟩))
    q.rip rfl rfl rfl (by
      change (if cond b 5 then pcAt 0xde else pcAt 0x18f) = _
      rw [ite_eq_left nz])
  have gt : gpr t = gpr b :=
    funext fun j => g.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl
  have flags : CoreTransfer.status t = CoreTransfer.status b :=
    g.agrees.agree .flags (by change _ ∉ [Component.rip]; decide) rfl
  refine ⟨t,r,gt.trans (gb.trans ga),?_⟩
  rw [CoreTransfer.cond,condHolds_8,flags,sign,BitVec.and_self,one]
  rfl

private theorem scan (ip : Binary.Site preludeCode s 0x77) (reg : Registers s)
    (count : gpr s 8 = 5) :
    ∃ t, Path OffGate s t ∧ t.external = s.external ∧
      Binary.Site ToolsElf.inputCode t 0xe4 ∧ Registers t ∧ gpr t 14 = 1 := by
  obtain ⟨u,p,gu⟩ := headerCheck ip
  have done : ¬ (dword s 8).toNat ≤ 4 := by rw [dword,count]; decide
  rw [ite_eq_right done] at p
  have um : Loaded u.external := by rw [p.mem]; exact reg.loaded
  obtain ⟨a,q,ga,sf⟩ := full (s := u) ⟨p.ready,p.rip,wide,um.code ToolsElf.inputFound⟩
  have am : Loaded a.external := by rw [q.mem]; exact um
  have site : Binary.Site preludeCode a 0xde := ⟨q.ready,q.rip,wide,am.code preludeFound⟩
  obtain ⟨t,r,gt⟩ := signBranch site.tracked
  rw [ite_eq_right (by rw [sf]; decide)] at r
  have mem := r.mem.trans (q.mem.trans p.mem)
  have tm : Loaded t.external := by rw [mem]; exact reg.loaded
  have path := (Path.early (.ofLocal p.route)).join
    ((Path.early (.ofLocal q.route)).join (Path.early (.ofLocal r.route)))
  rw [ga,gu] at gt
  exact ⟨t,path,mem,⟨r.ready,r.rip,wide,tm.code ToolsElf.inputFound⟩,
    reg.same mem (congrFun gt 4) (congrFun gt 5) (congrFun gt 13) (congrFun gt 12),
    congrFun gt 14⟩

structure PayloadLoop (s : CPU) (r : ReplyHead) (off : Nat) : Prop extends Registers s where
  site : Binary.Site ToolsElf.inputCode s 0x117
  count : gpr s 8 = word off
  remaining : off ≤ r.size
  size : gpr s 15 = word r.size
  accepted : afterHeader r = 0x10a
  header : Resident s.external 0x103feff83 r.bytes

theorem decode (ip : Binary.Site preludeCode s 0x77) (reg : Registers s)
    (count : gpr s 8 = 5) (r : ReplyHead) (bytes : Resident s.external 0x103feff83 r.bytes) :
    ∃ t, Path OffGate s t ∧ ((afterHeader r ≠ 0x10a ∧ ExitTrap t) ∨
      (t.external = s.external ∧ PayloadLoop t r 0)) := by
  obtain ⟨a,path,mem,site,ra,flag⟩ := scan ip reg count
  have addr : headerAddr a = 0x103feff83 := by rw [headerAddr,ra.bp]; rfl
  obtain ⟨b,q,kept,out⟩ := validate site r (by rw [addr,mem]; exact bytes)
    (ra.loaded.read (by rw [addr]; unfold Area; decide))
    (ra.loaded.read (by rw [addr]; unfold Area; decide))
  have rb : Registers b := ra.same q.mem (kept 4 (by decide)) (kept 5 (by decide))
    (kept 13 (by decide)) (kept 12 (by decide))
  have fl : gpr b 14 = 1 := (kept 14 (by decide)).trans flag
  have before := path.join (Path.early (.ofLocal q.route))
  by_cases valid : r.tag < 7
  · have size := (out valid).1
    by_cases fits : 0 < r.size ∧ r.size ≤ 65536
    · have yes : afterHeader r = 0x10a := by rw [afterHeader,ite_eq_left valid,ite_eq_left fits]
      rw [yes] at q
      obtain ⟨t,p,g⟩ := payloadStart q.toSite
      have regs := rb.same p.mem (congrFun g 4) (congrFun g 5) (congrFun g 13) (congrFun g 12)
      have same := p.mem.trans (q.mem.trans mem)
      refine ⟨t,before.join (.early (.ofLocal p.route)),.inr ⟨same,regs,p.toSite,
        congrFun g 8,Nat.zero_le _,(congrFun g 15).trans size,yes,?_⟩⟩
      rw [same]
      exact bytes
    · have no : afterHeader r = 0x55 := by rw [afterHeader,ite_eq_left valid,ite_eq_right fits]
      rw [no] at q
      have ep : Binary.Site preludeCode b 0x55 := ⟨q.ready,q.rip,wide,rb.loaded.code preludeFound⟩
      have stop : dword b 14 = 1 := by rw [dword,fl]; rfl
      obtain ⟨t,p,trap⟩ := exit55 ep stop rb.loaded rb.sp rb.ret
      exact ⟨t,before.join p,.inl ⟨by rw [no]; decide,trap⟩⟩
  · have no : afterHeader r = 0x50 := by rw [afterHeader,ite_eq_right valid]
    rw [no] at q
    obtain ⟨t,p,trap⟩ := exit50 q.rip q.ready fl rb.loaded rb.sp rb.ret
    exact ⟨t,before.join p,.inl ⟨by rw [no]; decide,trap⟩⟩

end JobChannel.HTTPS.Agent.ProcessTools.Main
