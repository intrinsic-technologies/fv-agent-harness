import Kernel.Proofs.FileExecSource
import Kernel.Proofs.ProcessFilesMkdirDelta

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Exec
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.KernelObjects.Ramfs (inoMode)
open Direct.ProcessRun (entryAddr execStack)
open SlotModel.ProcessRun.ExecPre (AtResolveUser AtRefusal PreKept CallMem resolveArgs
  lookupOutside LookupKeep lookupIndexAt lookupKept lookupRegisters lookupMode lookupMemory
  lookupReset resolveActualReturn PreCheckS)
open SlotModel.FsRun
open SlotModel.SysTransition.Driver
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 750000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a c d x : PlatformState} {i : Fin 16} {k l : Nat} {u z y : View} {claim : Prop}

def CheckFor (claim : Prop) (P : Check) : Check := fun k a c o =>
  P k a c o ∧ (claim → a.cpu.RIP ≠ 0x200cae) ∧
    (¬ claim → Frame Direct.FsRun.Metadata a.cpu.external c.cpu.external)

def Resolver (claim : Prop) : Prop :=
  ∀ {w e sig i k a} {u z : View}, SlotModel.KernelHandler w e sig →
    SlotModel.FsRun.FamilyFiles.ResolveInputs w e i a → SlotModel.KernelState a →
    restricted w a.cpu.external → AtResolveUser u.regs u.ram z → Matches z (view a) →
    u.regs[7] = entryAddr i →
    ∃ cost, Resume.PlanCost e sig (CheckFor claim (Resolve.CallTickS w e sig)) cost k a
      (fun l c => Resolve.CallResult w e sig k a 0x123fdb0 0x205039 l c ∧
        (claim → ∃ y, ProcessPath.Post a i 0x123fdb0 0x205039 y ∧ Matches y (view c)))

theorem historyResolver (resolve : ProcessPath.Plan) : Resolver True := by
  intro w e sig i k a u z handler inp seg hm h mt caller
  have args := (resolveArgs h).transfer mt
  have procAt : (view a).regs[7] = entryAddr i := by rw [mt.regs,h.proc,caller]
  obtain ⟨cost,_,plan⟩ := resolve (k := k) (s := 0x123fdb0) (ret := 0x205039) handler inp
    seg hm (mt.pc.trans h.pc) args.sp args.stack args.target procAt args.buf args.name
    args.sep args.out args.low
  refine ⟨cost,?_⟩
  apply (Resume.PlanCost.map plan (Q := CheckFor True (Resolve.CallTickS w e sig))
    (fun _ _ _ _ _ hit => ⟨hit.1,fun _ => hit.2,fun no => (no trivial).elim⟩)).weaken
  exact fun out => ⟨out.1,fun _ => out.2⟩

def Refused (claim : Prop) (w : InitialWorld) (e : PlatformEnv) (i : Fin 16)
    (u : View) (c : PlatformState) : Prop :=
  SlotModel.Selected w e i c ∧ FlowCert.DmaBacked c.cpu.external ∧
    ∃ z v, Matches z (view c) ∧ AtRefusal u.regs v z ∧
      v ≠ KernelObjects.Dispatch.kBlock ∧ (claim → v.msb = true) ∧
      Frame PreKept (execStack u.regs u.ram) z.ram

def Found (claim : Prop) (w : InitialWorld) (e : PlatformEnv) (i : Fin 16)
    (x : PlatformState) (u : View) : Resume.Post := fun _ c =>
  Refused claim w e i u c ∨ Arguments w e i u c ∧
    (claim → ProcessPath.Links x.cpu.external → Authorized x i)

def LookupCheck (claim : Prop) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) (i : Fin 16) : Check := fun t a c o =>
  CheckFor claim (PreCheckS i w e sig) t a c o ∧
    Frame c6iMetalLayout.ramfsPool.contains a.cpu.external c.cpu.external

theorem lookupPlan (resolve : Resolver claim) (he : EnvValid c6iMetalLayout e)
    (handler : SlotModel.KernelHandler w e sig) (sel : SlotModel.Selected w e i a)
    (dma : FlowCert.DmaBacked a.cpu.external) (hm : restricted w a.cpu.external)
    (h : AtResolveUser u.regs u.ram z) (mt : Matches z (view a))
    (src : Source x a i) (caller : u.regs[7] = entryAddr i)
    (cm : CallMem i (view a).ram) (inp : SlotModel.FsRun.FamilyFiles.ResolveInputs w e i a)
    (key : inoMode u.ram 2 = 0x8100) (ret : memLoad u.ram 0x123ff18 64 = 0x200cae) :
    ∃ cost, Resume.PlanCost e sig (LookupCheck claim w e sig i) cost k a
      (Found claim w e i x u) := by
  obtain ⟨n,run⟩ := resolve (k := k) (u := u) handler inp sel.kernel hm h mt caller
  suffices ∃ t, Resume.PlanCost e sig (LookupCheck claim w e sig i) (n+t) k a
      (Found claim w e i x u) by
    obtain ⟨t,path⟩ := this
    exact ⟨_,path⟩
  apply RunGuardCold.Cost.bindVariable (run.map (Q := LookupCheck claim w e sig i)
    (fun _ _ _ _ _ hit => ⟨⟨.inl (.inr (.inr (.inr hit.1))),hit.2⟩,pathPool sel.ready.world hit.1⟩))
  rintro l c ⟨out,semantic⟩
  obtain ⟨selected,ready⟩ := out.selectedReady sel hm dma (by
    intro v post
    apply post.frame.mono
    intro p hp
    apply lookupOutside h mt
    unfold BootPT.area at hp
    unfold LookupKeep Window
    omega)
  obtain ⟨y,post,exit⟩ := out.result
  have returned := resolveActualReturn h mt post exit
  have idx := lookupIndexAt h mt post exit
  have fr : Frame (fun p => Inputs p ∧ LookupKeep p) z.ram c.cpu.external := by
    rintro p ⟨inp,safe⟩
    exact (exit.mem p inp).trans ((post.frame p (lookupOutside h mt safe)).trans (mt.mem p inp))
  have nb : (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock := by
    rw [exit.regs]
    exact post.nonblocking
  have bad : (view c).regs[0] ≠ 0 → claim → (view c).regs[0].msb = true := by
    intro nz want
    obtain ⟨v,res,atC⟩ := semantic want
    rw [atC.regs] at nz ⊢
    exact res.signed.bad nz
  have kept := lookupKept h fr
  have saved := lookupRegisters h fr
  have tick : ∀ {t a d o}, Validation.Preserves (Framed.Step w e sig) t a d o ∧
      Ordinary.test e sig t a → LookupCheck claim w e sig i t a d o :=
    fun hit => ⟨⟨.inl (.inl hit.1.1),fun _ => hit.2,fun _ => hit.1.2.1⟩,hit.1.2.2⟩
  rcases decideLookup returned idx bad nb caller (saved.words ret) (lookupMode kept key) with
      ⟨t,v,neg,nonblock,proof⟩ | ⟨f,accepted,proof⟩
  · have plan := Framed.ExecValidation.followStable (k := l) (sig := sig) he selected ready.aperture
      proof (.refl _) (.refl _)
    refine ⟨_,(Resume.PlanCost.map plan (Q := LookupCheck claim w e sig i)
      (fun _ _ _ _ _ hit => tick hit)).weaken ?_⟩
    rintro _ d ⟨s,b,_,_,y,⟨hy,eq⟩,my,_⟩
    exact .inl ⟨s,b.aperture,y,v,my,hy,nonblock,neg,by rw [eq]; exact kept⟩
  · have plan := Framed.ExecValidation.followStable (k := l) (sig := sig) he selected ready.aperture
      proof (.refl _) (.refl _)
    obtain ⟨mem,words,pr⟩ := lookupReset (lookupMemory mt cm fr selected) saved selected f.val
    refine ⟨_,(Resume.PlanCost.map plan (Q := LookupCheck claim w e sig i)
      (fun _ _ _ _ _ hit => tick hit)).weaken ?_⟩
    rintro _ d ⟨s,b,_,_,v,hv,mv,st⟩
    refine .inr ⟨⟨s,b.aperture,v,mv,st,f.val,_,f.isLt,accepted.ordinary,hv,?_,?_,words,mem,pr⟩,?_⟩
    · exact memLoad_memStore_of_le _ _ rfl (by decide) _
    · refine Frame.afterWrite _ _ _ kept (by decide) ?_
      rintro p ⟨_,away⟩ lo hi
      simp only [BitVec.reduceToNat] at lo hi
      exact away (.inl ⟨by omega,by omega⟩)
    · intro want links
      obtain ⟨v,res,atC⟩ := semantic want
      exact authorized src links h mt res atC accepted

end Kernel.Proofs.Direct.ProcessFiles.Exec
