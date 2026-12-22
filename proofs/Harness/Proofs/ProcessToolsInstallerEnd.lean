import Harness.Proofs.ProcessToolsFileNext

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2800000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ProcessTools.Installer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Controller (word)
open ToolsShared ToolsArgs ToolsEffects
open ToolsElf (preludeCode preludeFound)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {s t u : CPU} {i : Nat} {v : BitVec 32} {e : Entry} {ok : Bool}

private theorem flat (row : manifest[i]? = some e) (lo : 0 < i) : ¬hasParent e := by
  obtain ⟨bound,eq⟩ := List.getElem?_eq_some_iff.mp row
  change i < 4 at bound
  subst e
  rcases (show i=1 ∨ i=2 ∨ i=3 by omega) with rfl | rfl | rfl
  · exact (by decide : (0x30e2 : Nat) ≠ 0x317f)
  · exact (by decide : (0x30bb : Nat) ≠ 0x317f)
  · exact (by decide : (0x31c2 : Nat) ≠ 0x317f)

theorem Boundary.nextFileChanged (h : Boundary s i v) (caller : SetupFrame s)
    (lo : 0 < i) (lt : i < 4) :
    ∃ (y : CPU), ∃ e, Changed s.external y.external SetupArea ∧ PendingOpen s y i e v := by
  have site := h.site
  rw [ite_eq_right (by omega : i ≠ 4)] at site
  have row : manifest[i]? = some (manifest[i]'lt) := List.getElem?_eq_getElem lt
  obtain ⟨a,p,change,scan⟩ := firstByte site h.mem h.words (entry_here h.mem h.words row)
    h.sp h.bp h.index
  rw [h.flag] at scan
  obtain ⟨b,q,same,tail⟩ := scan.firstParent
  have file := (tail.resolve_left (fun bad => flat row lo bad.1)).2
  obtain ⟨y,path,mem,call⟩ := file.fileCall
  have delta : Changed s.external y.external SetupArea := by rw [mem,same]; exact change
  exact ⟨y,_,delta,.early ((p.join q).join path),caller.keep delta,call⟩

theorem FileDone.boundaryChanged (h : FileDone t s ok) (caller : SetupFrame t) (call : FileCall t i e v) :
    ∃ y, Path OffGate s y ∧ Changed t.external y.external SetupArea ∧
      SetupFrame y ∧ Boundary y (i+1) (accumulated v ok) := by
  obtain ⟨u,path,delta,ret⟩ := h.leave call
  obtain ⟨y,rest,mem,ready⟩ := ret.advance
  have diff : Changed t.external y.external SetupArea := by
    rw [mem]
    exact delta.widen (by unfold Below SetupArea StackBelow; intros; omega)
  exact ⟨y,path.join (.early rest),diff,caller.keep diff,ready⟩

private def mainWords (m : Mem) : List Word :=
  [memLoad m 0x103feff48 64,memLoad m 0x103feff50 64,
   memLoad m 0x103feff58 64,memLoad m 0x103feff60 64,memLoad m 0x103feff68 64,
   0x103feffb0,pcAt 0x33]

private theorem callerWords (caller : SetupFrame s) :
    StackWords s.external 0x103feff48 (mainWords s.external) := by
  exact ⟨by decide,rfl,by decide,rfl,by decide,rfl,by decide,rfl,by decide,rfl,
    by decide,caller.saved,by decide,caller.ret,True.intro⟩

private theorem popStart (h : Boundary s 4 v) (caller : SetupFrame s) :
    ∃ a, Unwind installer s a 0x1887 0x103feff48 (mainWords s.external) ∧
      gpr a 0 = v.setWidth 64 := by
  have site : Binary.Site installer s 0x1883 := h.site
  obtain ⟨a,p,e⟩ := ToolsTrace.exec site.tracked 0x1887
    (add_r64_imm8_effect_step 0x100001883 0x48 0xc4 0x18 (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x100001883 0x48 0xc4 0x18 (by decide) (by decide) (by decide))
    site.rip rfl rfl rfl rfl
  have g : gpr a = setReg (gpr s) 4 (gpr s 4 + 0x18) := by
    refine written (t := a) (s := s) (d := 4) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl
  have sp : stackPtr a = stackPtr s + 0x18 := congrFun g 4
  exact ⟨a,⟨p,by rw [p.mem]; exact h.mem,by rw [sp,h.sp]; rfl,
    by rw [p.mem]; exact callerWords caller⟩,(congrFun g 0).trans h.result⟩

structure MainResult (u : CPU) (v : BitVec 32) : Prop where
  site : Binary.Site preludeCode u 0x33
  mem : Loaded u.external
  words : DataWords u.external
  sp : stackPtr u = 0x103feff80
  bp : gpr u 5 = 0x103feffb0
  value : gpr u 0 = v.setWidth 64

theorem Boundary.returnMainSame (h : Boundary s 4 v) (caller : SetupFrame s) :
    ∃ u, Path OffGate s u ∧ u.external = s.external ∧ MainResult u v := by
  obtain ⟨a,start,ga⟩ := popStart h caller
  unfold mainWords at start
  obtain ⟨b,p,_,kb⟩ := start.pop 0x1888 3 1
    (pop_r64_effect_step_data 0x100001887 0x5b (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100001887 0x5b (by decide)) rfl rfl rfl
  obtain ⟨c,q,_,kc⟩ := p.pop 0x188a 12 2
    (pop_r64_rex_effect_step_data 0x100001888 0x41 0x5c (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100001888 0x41 0x5c (by decide) (by decide)) rfl rfl rfl
  obtain ⟨d,r,_,kd⟩ := q.pop 0x188c 13 2
    (pop_r64_rex_effect_step_data 0x10000188a 0x41 0x5d (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x10000188a 0x41 0x5d (by decide) (by decide)) rfl rfl rfl
  obtain ⟨w,o,_,kw⟩ := r.pop 0x188e 14 2
    (pop_r64_rex_effect_step_data 0x10000188c 0x41 0x5e (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x10000188c 0x41 0x5e (by decide) (by decide)) rfl rfl rfl
  obtain ⟨x,m,_,kx⟩ := o.pop 0x1890 15 2
    (pop_r64_rex_effect_step_data 0x10000188e 0x41 0x5f (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x10000188e 0x41 0x5f (by decide) (by decide)) rfl rfl rfl
  obtain ⟨z,last,vz,kz⟩ := m.pop 0x1891 5 1
    (pop_r64_effect_step_data 0x100001890 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100001890 0x5d (by decide)) rfl rfl rfl
  obtain ⟨u,path,ready,ip,sp,mem,ku⟩ := last.back rfl rfl
  have live : Loaded u.external := by rw [mem]; exact h.mem
  refine ⟨u,.early (.ofLocal path),mem,⟨ready,ip,wide,live.code preludeFound⟩,
    live,by rw [mem]; exact h.words,sp,(ku 5 (by decide)).trans vz,?_⟩
  rw [ku 0 (by decide),kz 0 (by decide),kx 0 (by decide),kw 0 (by decide),
    kd 0 (by decide),kc 0 (by decide),kb 0 (by decide),ga]

end JobChannel.HTTPS.Agent.ProcessTools.Installer
