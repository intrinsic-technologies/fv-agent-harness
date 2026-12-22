import Harness.Proofs.ProcessToolsUnwind
import Harness.Proofs.ProcessToolsIssue
import Harness.Proofs.ProcessToolsInitial

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

namespace JobChannel.HTTPS.Agent.ProcessTools.Main
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open ToolsShared ToolsArgs
open ToolsElf (crtCode crtFound preludeCode utfCode utfFound)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {s : CPU}

def ReturnPC (m : Mem) : Prop := memLoad m 0x103feffb8 64 = pcAt 0x13

structure ExitTrap (s : CPU) : Prop where
  site : Binary.Site crtCode s 0x1b
  nr : gpr s 0 = 25
  loaded : Loaded s.external

private theorem finish (ip : s.RIP = pcAt 0x13) (ready : ReadyToStep s)
    (mem : Loaded s.external) : ∃ t, Path OffGate s t ∧ ExitTrap t := by
  have start : Binary.Site crtCode s 0x13 := ⟨ready,ip,wide,mem.code crtFound⟩
  obtain ⟨a,p,_⟩ := ToolsTrace.exec start.tracked 0x16
    (movsxd_r64_r32_effect_step 0x100000013 0x48 (by decide) 0xf8 (by decide))
    (movsxd_r64_r32_effect_exact 0x100000013 0x48 (by decide) 0xf8 (by decide))
    ip rfl rfl rfl rfl
  obtain ⟨t,q,e⟩ := ToolsTrace.exec p 0x1b
    (mov_r32_imm32_effect_step 0x100000016 0xb8 (by decide) 0x19)
    (mov_r32_imm32_effect_exact 0x100000016 0xb8 (by decide) 0x19)
    p.rip rfl rfl rfl rfl
  have regs : gpr t = setReg (gpr a) 0 25 := by
    refine written (t := t) (s := a) (d := 0) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl
  exact ⟨t,.early (.ofLocal q.route),q.toSite,congrFun regs 0,by rw [q.mem]; exact mem⟩

private def outerWords (m : Mem) : List Word :=
  [memLoad m 0x103feff88 64,memLoad m 0x103feff90 64,
   memLoad m 0x103feff98 64,memLoad m 0x103feffa0 64,
   memLoad m 0x103feffa8 64,memLoad m 0x103feffb0 64,pcAt 0x13]

private theorem outerSaved (h : ReturnPC s.external) :
    StackWords s.external 0x103feff88 (outerWords s.external) :=
  ⟨by decide,rfl,by decide,rfl,by decide,rfl,by decide,rfl,by decide,rfl,
    by decide,rfl,by decide,h,True.intro⟩

theorem leave (ip : s.RIP = pcAt 0x422) (ready : ReadyToStep s)
    (loaded : Loaded s.external) (stack : stackPtr s = 0x103feff80) (ret : ReturnPC s.external) :
    ∃ t, Path OffGate s t ∧ ExitTrap t := by
  have site : Binary.Site utfCode s 0x422 := ⟨ready,ip,wide,loaded.code utfFound⟩
  obtain ⟨a,p,e⟩ := ToolsTrace.exec site.tracked 0x426
    (add_r64_imm8_effect_step 0x100000422 0x48 0xc4 8 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x100000422 0x48 0xc4 8 (by decide) (by decide) (by decide))
    ip rfl rfl rfl rfl
  have g : gpr a = setReg (gpr s) 4 (gpr s 4 + 8) := by
    refine written (t := a) (s := s) (d := 4) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl
  have sp : stackPtr a = stackPtr s + 8 := congrFun g 4
  have start : Unwind utfCode s a 0x426 0x103feff88 (outerWords s.external) :=
    ⟨p,by rw [p.mem]; exact loaded,by rw [sp,stack]; rfl,
      by rw [p.mem]; exact outerSaved ret⟩
  unfold outerWords at start
  obtain ⟨b,pb,_,_⟩ := start.pop 0x427 3 1
    (pop_r64_effect_step_data 0x100000426 0x5b (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100000426 0x5b (by decide)) rfl rfl rfl
  obtain ⟨c,pc,_,_⟩ := pb.pop 0x429 12 2
    (pop_r64_rex_effect_step_data 0x100000427 0x41 0x5c (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100000427 0x41 0x5c (by decide) (by decide)) rfl rfl rfl
  obtain ⟨d,pd,_,_⟩ := pc.pop 0x42b 13 2
    (pop_r64_rex_effect_step_data 0x100000429 0x41 0x5d (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100000429 0x41 0x5d (by decide) (by decide)) rfl rfl rfl
  obtain ⟨w,pw,_,_⟩ := pd.pop 0x42d 14 2
    (pop_r64_rex_effect_step_data 0x10000042b 0x41 0x5e (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x10000042b 0x41 0x5e (by decide) (by decide)) rfl rfl rfl
  obtain ⟨x,px,_,_⟩ := pw.pop 0x42f 15 2
    (pop_r64_rex_effect_step_data 0x10000042d 0x41 0x5f (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x10000042d 0x41 0x5f (by decide) (by decide)) rfl rfl rfl
  obtain ⟨z,pz,_,_⟩ := px.pop 0x430 5 1
    (pop_r64_effect_step_data 0x10000042f 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x10000042f 0x5d (by decide)) rfl rfl rfl
  obtain ⟨u,route,r,i,_,mem,_⟩ := pz.back rfl rfl
  obtain ⟨t,tail,trap⟩ := finish i r (by rw [mem]; exact loaded)
  exact ⟨t,(Path.early (.ofLocal route)).join tail,trap⟩

theorem failed (site : Binary.Site preludeCode s 0x41d)
    (loaded : Loaded s.external) (stack : stackPtr s = 0x103feff80) (ret : ReturnPC s.external) :
    ∃ t, Path OffGate s t ∧ ExitTrap t := by
  have atFail : Binary.Site utfCode s 0x41d :=
    ⟨site.ready,site.rip,wide,loaded.code utfFound⟩
  obtain ⟨a,p,e⟩ := ToolsTrace.exec atFail.tracked 0x422
    (mov_r32_imm32_effect_step 0x10000041d 0xb8 (by decide) 1)
    (mov_r32_imm32_effect_exact 0x10000041d 0xb8 (by decide) 1)
    atFail.rip rfl rfl rfl rfl
  have g : gpr a = setReg (gpr s) 0 1 := by
    refine written (t := a) (s := s) (d := 0) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl
  have sp : stackPtr a = stackPtr s := congrFun g 4
  obtain ⟨t,path,trap⟩ := leave p.rip p.ready (by rw [p.mem]; exact loaded)
    (sp.trans stack) (by rw [p.mem]; exact ret)
  exact ⟨t,(Path.early (.ofLocal p.route)).join path,trap⟩

theorem exit55 (site : Binary.Site preludeCode s 0x55) (flag : dword s 14 = 1)
    (loaded : Loaded s.external) (stack : stackPtr s = 0x103feff80) (ret : ReturnPC s.external) :
    ∃ t, Path OffGate s t ∧ ExitTrap t := by
  obtain ⟨a,p,e⟩ := ToolsTrace.exec site.tracked 0x57
    (mov_r32_r32_effect_step 0x100000055 0xc3 (by decide))
    (mov_r32_r32_effect_exact 0x100000055 0xc3 (by decide))
    site.rip rfl rfl rfl rfl
  have ga : gpr a = setReg (gpr s) 3 ((dword s 0).setWidth 64) := by
    refine written (t := a) (s := s) (d := 3) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl
  obtain ⟨b,q,f⟩ := ToolsTrace.exec p 0x5a
    (test_r32_r32_rex_effect_step 0x100000057 0x45 0xf6 (by decide) (by decide))
    (test_r32_r32_rex_effect_exact 0x100000057 0x45 0xf6 (by decide) (by decide))
    p.rip rfl rfl rfl rfl
  have gb : gpr b = gpr a :=
    funext fun j => f.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  have test : cond b 5 = true := by
    have z : (CoreTransfer.status b).ZF = ((dword a 14 &&& dword a 14) == 0) := f.flags.2.2.2.1
    have eq : dword a 14 = dword s 14 := by rw [dword,ga]; rfl
    rw [CoreTransfer.cond,condHolds_5,z,BitVec.and_self,eq,flag]
    rfl
  obtain ⟨x,k,g⟩ := ToolsTrace.exec q 0x422
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000005a)
      (jcc_rel32_effect_step 0x10000005a 5 0x3c2) (fun _ ip =>
        ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) q.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000005a)
      (jcc_rel32_effect_exact 0x10000005a 5 0x3c2) (fun _ ip =>
        ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) q.wide⟩))
    q.rip rfl rfl rfl (by
      change (if cond b 5 then pcAt 0x422 else pcAt 0x60) = _
      rw [ite_eq_left test])
  have gx : gpr x = gpr b :=
    funext fun j => g.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl
  have sp : stackPtr x = stackPtr s := congrFun (gx.trans (gb.trans ga)) 4
  obtain ⟨t,path,trap⟩ := leave k.rip k.ready (by rw [k.mem]; exact loaded)
    (sp.trans stack) (by rw [k.mem]; exact ret)
  exact ⟨t,(Path.early (.ofLocal k.route)).join path,trap⟩

open Harness.Spec.Runtime Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (Call User)

theorem ExitTrap.issue {r : KernelRun} {k n j : Nat} (h : ExitTrap s)
    (kernel : Kernel) (cov : r.Covered (k+n))
    (pv : ToolsView r k n)
    (lo : k ≤ j) (hi : j < k+n) (active : Active r j 1 s) :
    (¬ Call large r.state 1 j ∧
      ∀ l ≤ k+n, ProcessView.Next r.state 1 j l → Active r l 1 s) ∨
    (Issued r 1 j s ∧ ProcessView.nr r.state j = 25 ∧
      ∀ l, j < l → l ≤ k+n → ¬ User r.state l 1) := by
  rcases active.issue kernel cov pv lo hi h.loaded (i := 0x1b) (by decide) h.site.rip with miss | hit
  · exact .inl miss
  have number : ProcessView.nr r.state j = 25 := by
    rw [ProcessView.nr,active.toSample.rax,h.nr]
    rfl
  refine .inr ⟨hit,number,?_⟩
  intro l lt le user
  exact pv.exit 1 j lo hi hit.call number l lt le user
    ((tools_pid kernel (cov.mono le) user).trans
      (tools_pid kernel (cov.mono (Nat.le_of_lt hi)) active.user).symm)

end JobChannel.HTTPS.Agent.ProcessTools.Main
