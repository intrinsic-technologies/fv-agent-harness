import Kernel.Proofs.ProcessExecValidateSteps

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.HighCert.ExecValidation
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.ExecValidation (Proof)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 900000

namespace Sites
export Kernel.Proofs.ExecValidationSites.Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.ArgvFramed
  (argvNull argvStartR loopCallR ptrEnd ptrFaultK ptrStrCall ptrTooManyK strFaultK strFullK strNextData)
export Kernel.Proofs.ExecValidationSites.Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.EnvFramed
  (envLoopCall envPtrEnd envPtrFaultK envPtrStrCall envStrFaultK envStrFullK envStrNextData envTooManyK envpNull envpStart)
export Kernel.Proofs.ExecValidationSites.Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.TailFramed
  (sourceCall validateOk validateFailK)

end Sites

def ArgvExit (w : InitialWorld) (e : PlatformEnv) (i : Fin 16) (rs : Direct.ProcessRun.Regs)
    (m0 : Ram) : Resume.Post := fun _ c =>
  SlotModel.Selected w e i c ∧ FlowCert.DmaBacked c.cpu.external ∧
  ∃ y, ((∃ v, AtRefusal rs v y ∧ (v ≠ KernelObjects.Dispatch.kBlock ∧ v.msb = true) ∧ Frame VecKeep m0 y.ram) ∨
      (∃ m, AtEnvp rs m y ∧ LoopMem i rs m ∧ LoopData true m ∧ Frame VecKeep m0 m)) ∧
    Direct.Matches y (view c) ∧ Frame (Resume.StableByte w) y.ram c.cpu.external

def EnvExit (w : InitialWorld) (e : PlatformEnv) (i : Fin 16) (rs : Direct.ProcessRun.Regs)
    (m0 : Ram) : Resume.Post := fun _ c =>
  SlotModel.Selected w e i c ∧ FlowCert.DmaBacked c.cpu.external ∧
  ∃ y, ((∃ v, AtRefusal rs v y ∧ (v ≠ KernelObjects.Dispatch.kBlock ∧ v.msb = true) ∧ Frame VecKeep m0 y.ram) ∨
      (∃ m, AtSource rs m y ∧ LoopMem i rs m ∧ ExecArgs m ∧ Frame VecKeep m0 m)) ∧
    Direct.Matches y (view c) ∧ Frame (Resume.StableByte w) y.ram c.cpu.external

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {m0 : Ram}

theorem refuseArgv {n j : Nat} {z : View} {a : PlatformState} {i : Fin 16}
    {rs : Direct.ProcessRun.Regs} {v : Addr} (he : EnvValid c6iMetalLayout e)
    (sel : SlotModel.Selected w e i a) (back : FlowCert.DmaBacked a.cpu.external)
    (proof : Proof n z
      (fun y => AtRefusal rs v y ∧ Frame VecKeep z.ram y.ram))
    (nb : v ≠ KernelObjects.Dispatch.kBlock ∧ v.msb = true) (kz : Frame VecKeep m0 z.ram)
    (mt : Direct.Matches z (view a)) (stable : Frame (Resume.StableByte w) z.ram a.cpu.external) :
    Resume.PlanCost e sig (Tick w e sig) n j a (ArgvExit w e i rs m0) :=
  (segment he sel back proof mt stable).weaken fun ⟨s,b,y,⟨hy,fy⟩,my,sy⟩ =>
    ⟨s,b,y,.inl ⟨v,hy,nb,kz.trans fy⟩,my,sy⟩

theorem refuseEnv {n j : Nat} {z : View} {a : PlatformState} {i : Fin 16}
    {rs : Direct.ProcessRun.Regs} {v : Addr} (he : EnvValid c6iMetalLayout e)
    (sel : SlotModel.Selected w e i a) (back : FlowCert.DmaBacked a.cpu.external)
    (proof : Proof n z
      (fun y => AtRefusal rs v y ∧ Frame VecKeep z.ram y.ram))
    (nb : v ≠ KernelObjects.Dispatch.kBlock ∧ v.msb = true) (kz : Frame VecKeep m0 z.ram)
    (mt : Direct.Matches z (view a)) (stable : Frame (Resume.StableByte w) z.ram a.cpu.external) :
    Resume.PlanCost e sig (Tick w e sig) n j a (EnvExit w e i rs m0) :=
  (segment he sel back proof mt stable).weaken fun ⟨s,b,y,⟨hy,fy⟩,my,sy⟩ =>
    ⟨s,b,y,.inl ⟨v,hy,nb,kz.trans fy⟩,my,sy⟩

theorem argvIter {i : Fin 16} {rs : Direct.ProcessRun.Regs} (hw : valid w)
    (he : EnvValid c6iMetalLayout e) (handler : KernelHandler w e sig) (slot : i ≠ 0)
    (proc : rs[7] = Kernel.Spec.Guarantees.Transport.proc .pinned i) {k j : Nat}
    {a : PlatformState} (hk : k < 32) (h : ArgvAtD w e i rs m0 k j a) :
    ∃ n, Resume.PlanCost e sig (Tick w e sig) n j a
      (fun l d => (k+1 < 32 ∧ ArgvAtD w e i rs m0 (k+1) l d) ∨ ArgvExit w e i rs m0 l d) := by
  obtain ⟨sel,back,m,z,hz,r13,mt,st,lm,dm,km⟩ := h
  have pfacts : ∀ x, (AtPtrCopy rs m k x ∧ x.regs[13] = rs[1]) →
      PtrCall i (rs[2] + BitVec.ofNat 64 (8*k)) 0x201a05 x := by
    rintro x ⟨hx,_⟩
    have lx : LoopMem i rs x.ram := by rw [hx.ram]; exact lm.ret _
    exact ptrCall hx proc lx.call.layout lx.call.tree lx.call.backed lx.present
  obtain ⟨n1,p1⟩ := ptrStage (j := j) hw he handler slot sel back (Sites.loopCallR hz r13) mt st pfacts
  obtain ⟨n2,q⟩ := RunGuardCold.Cost.bindVariable
    (S := fun l d => (k+1 < 32 ∧ ArgvAtD w e i rs m0 (k+1) l d) ∨ ArgvExit w e i rs m0 l d) p1 (by
    rintro l c1 ⟨sel1,back1,x,y,⟨hx,x13⟩,r,my,sy⟩
    have lx : LoopMem i rs x.ram := by rw [hx.ram]; exact lm.ret _
    have ly := lx.ptr r
    have dx : LoopData false x.ram := by rw [hx.ram]; exact dm.ret _
    have dy := dx.ptr r
    have kx : Frame VecKeep m0 x.ram := by rw [hx.ram]; exact km.trans (vec_ret _ _)
    have ky : Frame VecKeep m0 y.ram := kx.trans (vec_ptr r)
    have pr := ptrReturn hx x13 r
    have mty := my.direct
    rcases r.classify with zero | fault
    · by_cases null : memLoad y.ram 0x123fec0 64 = 0
      · refine ⟨_,(segment he sel1 back1 (Sites.ptrEnd pr zero null) mty sy).weaken ?_⟩
        rintro l2 c2 ⟨s2,b2,y2,hy2,m2,st2⟩
        exact .inr ⟨s2,b2,y2,.inr ⟨y.ram,hy2,ly,dy.env,ky⟩,m2,st2⟩
      by_cases room : (vecCount y.ram).toNat ≤ 31
      · have sfacts : ∀ x', AtStrCopy rs y.ram k (memLoad y.ram 0x123fec0 64) x' →
            UserCopy.Str.Caller i 0x123fe60 0x201a6d x' ∧
            x'.regs[6] = memLoad y.ram 0x210b18 64 + 0x210b20 ∧
            x'.regs[1] = 0x1000 - memLoad y.ram 0x210b18 64 := by
          intro x' hx'
          have lx' : LoopMem i rs x'.ram := by rw [hx'.ram]; exact ly.ret _
          exact ⟨strCaller hx' proc lx'.call.layout lx'.call.tree lx'.call.backed ly.len,
            hx'.dst,hx'.room⟩
        obtain ⟨n3,p3⟩ := strStage (j := l) he handler slot sel1 back1
          (Sites.ptrStrCall pr zero rfl null room) mty sy ly.len sfacts
        obtain ⟨n4,q4⟩ := RunGuardCold.Cost.bindVariable
          (S := fun l d => (k+1 < 32 ∧ ArgvAtD w e i rs m0 (k+1) l d) ∨ ArgvExit w e i rs m0 l d) p3 (by
          rintro l3 c3 ⟨s3,b3,x',y',hx',post,my',sy'⟩
          have lx' : LoopMem i rs x'.ram := by rw [hx'.ram]; exact ly.ret _
          have ly' := lx'.str post hx'.dst hx'.room ly.len
          have kx' : Frame VecKeep m0 x'.ram := by rw [hx'.ram]; exact ky.trans (vec_ret _ _)
          have ky' : Frame VecKeep m0 y'.ram := kx'.trans (vec_str post hx'.dst hx'.room ly.len)
          obtain ⟨sc,vc,sl⟩ := strReturn hx' post ly.ew ly.len
          have my'd := my'.direct
          obtain ⟨nn,_,out⟩ := post.result
          generalize hv : y'.regs[0] = v at out
          cases out with
          | nul jj lt before zb =>
            have Lf : (memLoad y.ram 0x210b18 64).toNat ≤ 0x1000 := ly.len
            have eqfg : (memLoad y.ram 0x210b18 64).toNat =
                (memLoad y.ram (0x210b18#64) 64).toNat := rfl
            have e2 : (0x1000 - memLoad y.ram 0x210b18 64).toNat =
                0x1000 - (memLoad y.ram 0x210b18 64).toNat := by
              simp [BitVec.toNat_sub]
              omega
            have rr : x'.regs[1].toNat = 0x1000 - (memLoad y.ram 0x210b18 64).toNat := by
              rw [hx'.room,e2]
            have pos : y'.regs[0].msb = false := by rw [hv]; exact bump_msb (by omega)
            by_cases more : k+1 < 32
            · refine ⟨_,(segment he s3 b3 (Sites.strNextData sc pos more (by rw [vc]; exact room)
                ly'.ew (dy.str hx'.ram hx'.dst hx'.room post pos)) my'd sy').weaken ?_⟩
              rintro l4 c4 ⟨s4,b4,y4,⟨m4,hy4,fr4,len4,r4,d4⟩,m4',st4⟩
              refine .inl ⟨more,s4,b4,m4,y4,hy4,r4,m4',st4,ly'.next fr4 ?_,d4,ky'.trans (vec_next fr4)⟩
              rw [len4,hv,sl]
              have := ly.len
              unfold bump
              simp [BitVec.toNat_add]
              omega
            · exact ⟨_,Resume.PlanCost.weaken (refuseArgv he s3 b3 (Sites.strFullK sc pos (by omega) (by rw [vc]; exact room)
                ly'.sf) (by decide) ky' my'd sy') fun h => .inr h⟩
          | full all =>
            exact ⟨_,Resume.PlanCost.weaken (refuseArgv he s3 b3 (Sites.strFaultK sc.toStrReturned (by rw [hv]; decide) ly'.sf)
              (by rw [hv]; decide) ky' my'd sy') fun h => .inr h⟩
          | miss jj lt before absent =>
            exact ⟨_,Resume.PlanCost.weaken (refuseArgv he s3 b3 (Sites.strFaultK sc.toStrReturned (by rw [hv]; decide) ly'.sf)
              (by rw [hv]; decide) ky' my'd sy') fun h => .inr h⟩)
        exact ⟨_,q4⟩
      · exact ⟨_,Resume.PlanCost.weaken (refuseArgv he sel1 back1 (Sites.ptrTooManyK pr zero rfl null (by omega) ly.sf) (by decide) ky mty sy) fun h => .inr h⟩
    · exact ⟨_,Resume.PlanCost.weaken (refuseArgv he sel1 back1 (Sites.ptrFaultK pr (by rw [fault]; decide) ly.sf) (by decide) ky mty sy) fun h => .inr h⟩)
  exact ⟨_,q⟩

theorem argvLoop {i : Fin 16} {rs : Direct.ProcessRun.Regs} (hw : valid w)
    (he : EnvValid c6iMetalLayout e) (handler : KernelHandler w e sig) (slot : i ≠ 0)
    (proc : rs[7] = Kernel.Spec.Guarantees.Transport.proc .pinned i) {j : Nat}
    {a : PlatformState} (h : ArgvAtD w e i rs m0 0 j a) :
    ∃ n, Resume.PlanCost e sig (Tick w e sig) n j a (ArgvExit w e i rs m0) :=
  ProcessRun.ExecPre.loopPlan (Iter := fun k => ArgvAtD w e i rs m0 k)
    (fun hk it => argvIter hw he handler slot proc hk it) h

theorem envIter {i : Fin 16} {rs : Direct.ProcessRun.Regs} (hw : valid w)
    (he : EnvValid c6iMetalLayout e) (handler : KernelHandler w e sig) (slot : i ≠ 0)
    (proc : rs[7] = Kernel.Spec.Guarantees.Transport.proc .pinned i) {k j : Nat}
    {a : PlatformState} (hk : k < 32) (h : EnvAtD w e i rs m0 k j a) :
    ∃ n, Resume.PlanCost e sig (Tick w e sig) n j a
      (fun l d => (k+1 < 32 ∧ EnvAtD w e i rs m0 (k+1) l d) ∨ EnvExit w e i rs m0 l d) := by
  obtain ⟨sel,back,m,z,hz,mt,st,lm,dm,km⟩ := h
  have pfacts : ∀ x, AtEnvPtrCopy rs m k x →
      PtrCall i (rs[1] + BitVec.ofNat 64 (8*k)) 0x201b14 x := by
    intro x hx
    have lx : LoopMem i rs x.ram := by rw [hx.ram]; exact lm.ret _
    exact envPtrCall hx proc lx.call.layout lx.call.tree lx.call.backed lx.present
  obtain ⟨n1,p1⟩ := ptrStage (j := j) hw he handler slot sel back (Sites.envLoopCall hz) mt st pfacts
  obtain ⟨n2,q⟩ := RunGuardCold.Cost.bindVariable
    (S := fun l d => (k+1 < 32 ∧ EnvAtD w e i rs m0 (k+1) l d) ∨ EnvExit w e i rs m0 l d) p1 (by
    rintro l c1 ⟨sel1,back1,x,y,hx,r,my,sy⟩
    have lx : LoopMem i rs x.ram := by rw [hx.ram]; exact lm.ret _
    have ly := lx.ptr r
    have dx : LoopData true x.ram := by rw [hx.ram]; exact dm.ret _
    have dy := dx.ptr r
    have kx : Frame VecKeep m0 x.ram := by rw [hx.ram]; exact km.trans (vec_ret _ _)
    have ky : Frame VecKeep m0 y.ram := kx.trans (vec_ptr r)
    have pr := envPtrReturn hx r lm.ew
    have mty := my.direct
    rcases r.classify with zero | fault
    · by_cases null : memLoad y.ram 0x123fec0 64 = 0
      · refine ⟨_,(segment he sel1 back1 (Sites.envPtrEnd pr zero null) mty sy).weaken ?_⟩
        rintro l2 c2 ⟨s2,b2,y2,hy2,m2,st2⟩
        exact .inr ⟨s2,b2,y2,.inr ⟨y.ram,hy2,ly,dy.args,ky⟩,m2,st2⟩
      by_cases room : (vecCount y.ram).toNat ≤ 31
      · have sfacts : ∀ x', AtEnvStrCopy rs y.ram k (memLoad y.ram 0x123fec0 64) x' →
            UserCopy.Str.Caller i 0x123fe60 0x201b7d x' ∧
            x'.regs[6] = memLoad y.ram 0x210b18 64 + 0x210b20 ∧
            x'.regs[1] = 0x1000 - memLoad y.ram 0x210b18 64 := by
          intro x' hx'
          have lx' : LoopMem i rs x'.ram := by rw [hx'.ram]; exact ly.ret _
          exact ⟨envStrCaller hx' proc lx'.call.layout lx'.call.tree lx'.call.backed ly.len,
            hx'.dst,hx'.room⟩
        obtain ⟨n3,p3⟩ := strStage (j := l) he handler slot sel1 back1
          (Sites.envPtrStrCall pr zero rfl null room) mty sy ly.len sfacts
        obtain ⟨n4,q4⟩ := RunGuardCold.Cost.bindVariable
          (S := fun l d => (k+1 < 32 ∧ EnvAtD w e i rs m0 (k+1) l d) ∨ EnvExit w e i rs m0 l d) p3 (by
          rintro l3 c3 ⟨s3,b3,x',y',hx',post,my',sy'⟩
          have lx' : LoopMem i rs x'.ram := by rw [hx'.ram]; exact ly.ret _
          have ly' := lx'.str post hx'.dst hx'.room ly.len
          have kx' : Frame VecKeep m0 x'.ram := by rw [hx'.ram]; exact ky.trans (vec_ret _ _)
          have ky' : Frame VecKeep m0 y'.ram := kx'.trans (vec_str post hx'.dst hx'.room ly.len)
          obtain ⟨sc,vc,sl⟩ := envStrReturn hx' post ly.ew ly.len
          have my'd := my'.direct
          obtain ⟨nn,_,out⟩ := post.result
          generalize hv : y'.regs[0] = v at out
          cases out with
          | nul jj lt before zb =>
            have Lf : (memLoad y.ram 0x210b18 64).toNat ≤ 0x1000 := ly.len
            have eqfg : (memLoad y.ram 0x210b18 64).toNat =
                (memLoad y.ram (0x210b18#64) 64).toNat := rfl
            have e2 : (0x1000 - memLoad y.ram 0x210b18 64).toNat =
                0x1000 - (memLoad y.ram 0x210b18 64).toNat := by
              simp [BitVec.toNat_sub]
              omega
            have rr : x'.regs[1].toNat = 0x1000 - (memLoad y.ram 0x210b18 64).toNat := by
              rw [hx'.room,e2]
            have pos : y'.regs[0].msb = false := by rw [hv]; exact bump_msb (by omega)
            by_cases more : k+1 < 32
            · refine ⟨_,(segment he s3 b3 (Sites.envStrNextData sc pos more (by rw [vc]; exact room) (dy.str hx'.ram hx'.dst hx'.room post pos)) my'd sy').weaken ?_⟩
              rintro l4 c4 ⟨s4,b4,y4,⟨m4,hy4,fr4,len4,d4⟩,m4',st4⟩
              refine .inl ⟨more,s4,b4,m4,y4,hy4,m4',st4,ly'.nextE fr4 ?_,d4,ky'.trans (vec_nextE fr4)⟩
              rw [len4,hv,sl]
              have := ly.len
              unfold bump
              simp [BitVec.toNat_add]
              omega
            · exact ⟨_,Resume.PlanCost.weaken (refuseEnv he s3 b3 (Sites.envStrFullK sc pos (by omega) (by rw [vc]; exact room)
                ly'.sf) (by decide) ky' my'd sy') fun h => .inr h⟩
          | full all =>
            exact ⟨_,Resume.PlanCost.weaken (refuseEnv he s3 b3 (Sites.envStrFaultK sc.toEnvStrReturned (by rw [hv]; decide) ly'.sf)
              (by rw [hv]; decide) ky' my'd sy') fun h => .inr h⟩
          | miss jj lt before absent =>
            exact ⟨_,Resume.PlanCost.weaken (refuseEnv he s3 b3 (Sites.envStrFaultK sc.toEnvStrReturned (by rw [hv]; decide) ly'.sf)
              (by rw [hv]; decide) ky' my'd sy') fun h => .inr h⟩)
        exact ⟨_,q4⟩
      · exact ⟨_,Resume.PlanCost.weaken (refuseEnv he sel1 back1 (Sites.envTooManyK pr zero rfl null (by omega) ly.sf) (by decide) ky mty sy) fun h => .inr h⟩
    · exact ⟨_,Resume.PlanCost.weaken (refuseEnv he sel1 back1 (Sites.envPtrFaultK pr (by rw [fault]; decide) ly.sf) (by decide) ky mty sy) fun h => .inr h⟩)
  exact ⟨_,q⟩

theorem envLoop {i : Fin 16} {rs : Direct.ProcessRun.Regs} (hw : valid w)
    (he : EnvValid c6iMetalLayout e) (handler : KernelHandler w e sig) (slot : i ≠ 0)
    (proc : rs[7] = Kernel.Spec.Guarantees.Transport.proc .pinned i) {j : Nat}
    {a : PlatformState} (h : EnvAtD w e i rs m0 0 j a) :
    ∃ n, Resume.PlanCost e sig (Tick w e sig) n j a (EnvExit w e i rs m0) :=
  ProcessRun.ExecPre.loopPlan (Iter := fun k => EnvAtD w e i rs m0 k)
    (fun hk it => envIter hw he handler slot proc hk it) h

theorem envPart {i : Fin 16} {rs : Direct.ProcessRun.Regs} (hw : valid w)
    (he : EnvValid c6iMetalLayout e) (handler : KernelHandler w e sig) (slot : i ≠ 0)
    (proc : rs[7] = Kernel.Spec.Guarantees.Transport.proc .pinned i) {j : Nat}
    {a : PlatformState} {m : Ram} {z : View} (sel : SlotModel.Selected w e i a)
    (back : FlowCert.DmaBacked a.cpu.external) (h : AtEnvp rs m z)
    (mt : Direct.Matches z (view a)) (stable : Frame (Resume.StableByte w) z.ram a.cpu.external)
    (lm : LoopMem i rs m) (dm : LoopData true m) (km : Frame VecKeep m0 m) :
    ∃ n, Resume.PlanCost e sig (Tick w e sig) n j a (EnvExit w e i rs m0) := by
  by_cases null : rs[1] = 0
  · exact ⟨_,(segment he sel back (Sites.envpNull h null) mt stable).weaken
      fun ⟨s,b,y,hy,my,sy⟩ => ⟨s,b,y,.inr ⟨m,hy,lm,dm.args,km⟩,my,sy⟩⟩
  · obtain ⟨n,q⟩ := RunGuardCold.Cost.bindVariable (S := EnvExit w e i rs m0)
      (segment (j := j) he sel back (Sites.envpStart h null) mt stable) (by
        rintro l c ⟨s,b,y,hy,my,sy⟩
        exact envLoop hw he handler slot proc ⟨s,b,m,y,hy,my,sy,lm,dm,km⟩)
    exact ⟨_,q⟩

theorem vectorsPlan {i : Fin 16} {rs : Direct.ProcessRun.Regs} (hw : valid w)
    (he : EnvValid c6iMetalLayout e) (handler : KernelHandler w e sig) (slot : i ≠ 0)
    (proc : rs[7] = Kernel.Spec.Guarantees.Transport.proc .pinned i) {j : Nat}
    {a : PlatformState} {m : Ram} {z : View} (sel : SlotModel.Selected w e i a)
    (back : FlowCert.DmaBacked a.cpu.external) (h : AtArgv rs m z)
    (mt : Direct.Matches z (view a)) (stable : Frame (Resume.StableByte w) z.ram a.cpu.external)
    (cm : CallMem i (resetArgs m)) (sf : SavedFrame rs (resetArgs m))
    (pr : ∀ j, j < 8 → (peek (resetArgs m) (0x123fec0 + bump j)).isSome) :
    ∃ n, Resume.PlanCost e sig (Tick w e sig) n j a (EnvExit w e i rs m) := by
  have lm := loopMemStart cm sf pr
  have dm := loopDataStart rs m
  have km := vec_start m rs[1]
  by_cases null : rs[2] = 0
  · obtain ⟨n,q⟩ := RunGuardCold.Cost.bindVariable (S := EnvExit w e i rs m)
      (segment (j := j) he sel back (Sites.argvNull h null) mt stable) (by
        rintro l c ⟨s,b,y,hy,my,sy⟩
        exact envPart hw he handler slot proc s b hy my sy lm dm.env km)
    exact ⟨_,q⟩
  · obtain ⟨n,q⟩ := RunGuardCold.Cost.bindVariable (S := EnvExit w e i rs m)
      (segment (j := j) he sel back (Sites.argvStartR h null) mt stable) (by
        rintro l c ⟨s,b,y,⟨hy,r13⟩,my,sy⟩
        obtain ⟨n1,p1⟩ := argvLoop hw he handler slot proc ⟨s,b,_,y,hy,r13,my,sy,lm,dm,km⟩
        obtain ⟨n2,q2⟩ := RunGuardCold.Cost.bindVariable (S := EnvExit w e i rs m) p1 (by
          rintro l2 c2 ⟨s2,b2,y2,out,my2,sy2⟩
          rcases out with ⟨v,hv⟩ | ⟨m2,hy2,lm2,dm2,km2⟩
          · exact ⟨0,.here ⟨s2,b2,y2,.inl ⟨v,hv⟩,my2,sy2⟩⟩
          · exact envPart hw he handler slot proc s2 b2 hy2 my2 sy2 lm2 dm2 km2)
        exact ⟨_,q2⟩)
    exact ⟨_,q⟩

end Kernel.Proofs.Direct.SlotModel.HighCert.ExecValidation

namespace Kernel.Proofs.Direct.ProcessFiles.Exec.Validation
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Direct.ProcessRun (execStack)
open SlotModel.ProcessRun.ExecPre (routeCaller PreKept VecKeep)
open SlotModel.HighCert.ExecValidation (vectorsPlan)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 640000

theorem vectors : Vectors := by
  intro w e sig i a u k c hw he handler slot route arg
  obtain ⟨sel,dma,z,mt,stable,n,t,small,other,atArg,ino,kept,saved,cm,pr⟩ := arg
  obtain ⟨caller,ret⟩ := routeCaller route
  obtain ⟨cost,run⟩ := vectorsPlan (j := k) hw he handler slot caller sel dma atArg
    mt stable cm (saved.words ret) pr
  have carry {r : Ram} (fr : Frame VecKeep t r) : Frame PreKept (execStack u.regs u.ram) r :=
    kept.trans (fr.mono fun _ hp => .inr hp.2)
  suffices ∃ m, Resume.PlanCost e sig (SlotModel.HighCert.ExecValidation.Tick w e sig)
      (cost+m) k c (fun t d => Decision w e i u t d ∨ Source w e i u d) by
    obtain ⟨m,path⟩ := this
    exact ⟨cost+m,path⟩
  apply RunGuardCold.Cost.bindVariable run
  rintro l d ⟨s,b,y,out,my,sy⟩
  rcases out with ⟨v,refused,⟨nb,sign⟩,fr⟩ | ⟨r,src,_,args,fr⟩
  · exact ⟨0,.here (.inl ⟨s,b,.inl ⟨y,v,my,refused,nb,sign,carry fr⟩⟩)⟩
  · have inside : Inside VecKeep 0x123fedc 4 :=
      ⟨by decide,by decide,fun _ lo hi => .inl ⟨lo,hi⟩⟩
    have number := (fr.load (a := 0x123fedc) (n := 32) inside).trans ino
    have proof := SlotModel.HighCert.ExecValidation.Sites.sourceCall src number small
    refine ⟨10,(SlotModel.HighCert.ExecValidation.segment (j := l) he s b proof my sy).weaken ?_⟩
    rintro _ _ ⟨ss,dd,y',entry,match',stable'⟩
    exact .inr ⟨ss,dd,y',match',stable',n,r,small,other,entry,args,carry fr⟩

end Kernel.Proofs.Direct.ProcessFiles.Exec.Validation
