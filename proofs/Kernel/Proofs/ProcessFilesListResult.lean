import Kernel.Proofs.ProcessFilesListWords
import Kernel.Proofs.ProcessFilesListDelivery

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Listing
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.KernelObjects.Ramfs (ofKind)
open SlotModel (KernelHandler kernelHandler)
open SlotModel.SysTransition (IssuedCall)
open SlotModel.FsRun.FamilyFiles
open RunGuardCold.Fresh (Tick finishAt)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open ProcessView.Files (Applied ListDir File mode offset)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b h : PlatformState} {i : Fin 16} {j l n : Nat} {ip : Addr}

def Kinds (x : PlatformState) (i : Fin 16) : Prop :=
  ∀ o u, File x i x.cpu.GPR[7].toNat o u → ofKind x.cpu.external o.val = 2 →
    mode x.cpu.external u &&& 0o170000 = 0o40000

def Outcome (x : PlatformState) (i : Fin 16) (c : PlatformState) : Prop :=
  c.cpu.GPR[0].toInt < 0 ∨
    ListDir x c i x.cpu.GPR[7].toNat x.cpu.GPR[6].toNat x.cpu.GPR[2].toNat c.cpu.GPR[0].toNat

theorem body (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff ≠ 0)
    (arr : Arrived w e sig b j i ip 11 l h)
    (domain : Domain (traceWith e sig b j).cpu.external) (kinds : Kinds (traceWith e sig b j) i) :
    ∃ cost, 0 < cost ∧ Plan w e sig b cost l h fun t c =>
      ListEnd w e sig b l h t c ∧ Outcome (traceWith e sig b j) i c := by
  have input := arr.scalar
  have records := arr.records
  obtain ⟨k,a,pre,src,hist,rd,kc,_,_,hm,x,y,fresh,hd,mt⟩ := arr
  have ae := allowedEntry ent.src src fresh hd mt cap
  have pc : (view h).pc = 0x2043b0 := mt.pc.trans hd.pc
  have handler : KernelHandler w e sig := kernelHandler call.env
  rcases Kernel.Proofs.ListReplay.Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.listSplit pc ae
      with ⟨cost,r,pos,neg,nb,proof⟩ | ⟨small,slot,dir,space⟩
  · have path :=
      Kernel.Proofs.ListReplay.Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.listEarly
        (b := b) (l := l) handler rd kc nb proof
    refine ⟨cost,pos,(CopyGuard.Caller.PlanCost.map (Q := DentsVisit w e sig b) path
      (fun _ _ _ _ _ hit => dentsOrdinary rd.world hit)).weaken ?_⟩
    rintro _ c ⟨stop,value⟩
    exact ⟨stop,.inl (show (view c).regs[0].toInt < 0 by rw [value]; exact neg)⟩
  have ctx := resolveInputs ent.src call pre src hist fresh hd mt ae (.zero _ _) (.refl _) rd
  have fd : DentsInput w e i h := ⟨ctx.context,ae,small,slot,dir,space⟩
  obtain ⟨o,u,ptr,held,kind⟩ := directory ent.src.resources.tables input fd
  obtain ⟨cost,pos,path⟩ := directoryPlan (l := l) (b := b) fd handler pc kc hm
    input records ptr held domain
  let s := traceWith e sig b j
  obtain ⟨len,run⟩ := RunGuardCold.Cost.bindVariable path
    (S := Sent w e sig b l h i s.cpu.external u (offset s.cpu.external o)
      (min s.cpu.GPR[2].toNat 4096 / 72)) fun packed => send fd handler hm packed
  refine ⟨cost+len,by omega,run.weaken ?_⟩
  rintro t c ⟨stop,result⟩
  refine ⟨stop,?_⟩
  rcases result with neg | ⟨bytes,entries,value,delivered⟩
  · exact .inl neg
  rw [input.len] at space
  rw [input.buf] at delivered
  rw [ptr] at entries
  refine .inr ⟨space,o,u,bytes,held,file_frame (input.tables.trans stop.2.2.tables) held,
    kinds o u held kind,?_,value,delivered⟩
  rw [← position_at c.cpu.external o]
  exact entries

def Detailed (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (j : Nat) (i : Fin 16) (ip : Addr) : Resume.Post := fun t c =>
  ListAt w e sig b j i ip t c ∧ Outcome (traceWith e sig b j) i c

theorem detailedPlan (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 11)
    (cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff ≠ 0)
    (domain : Domain (traceWith e sig b j).cpu.external) (kinds : Kinds (traceWith e sig b j) i) :
    Resume.PrefixPlan e sig (Prior (Tick w e sig b)) (j+1) (traceWith e sig b (j+1))
      (Detailed w e sig b j i ip) := by
  apply (arrival ent call nr (by decide)).bind
  intro l h arrived
  obtain ⟨cost,pos,path⟩ := body ent call cap arrived domain kinds
  have records := arrived.records
  have saved := arrived
  obtain ⟨k,a,pre,src,hist,rd,_,kp,dk,_,_,_,fresh,hd,mt⟩ := arrived
  have lo := pre.fold (fun u _ => j+1 ≤ u) (Nat.le_refl _) (fun _ _ _ _ p _ _ => Nat.le.step p)
  have le := hist.fold (fun u _ => j+1 ≤ u) lo (fun _ _ _ _ p _ _ => Nat.le.step p)
  apply ((Resume.PlanCost.history path).toPrefix.map (Q := Prior (Tick w e sig b)) (fun _ _ _ _ _ hit =>
    ⟨.inr (.inr hit.1.2),hit.1.2.strong.1.1.1.kernel,hit.2⟩)).weaken
  rintro t c ⟨span,long,⟨en,nb,changes⟩,out⟩
  exact ⟨⟨finishAt ent.src call pre src hist rd kp dk fresh hd mt en,nb,by omega,
    changes.before records,l,h,saved,span.map (fun _ _ _ _ _ z => z.1)⟩,out⟩

theorem result (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 11)
    (cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff ≠ 0)
    (domain : Domain (traceWith e sig b j).cpu.external) (kinds : Kinds (traceWith e sig b j) i)
    (lt : j < l) (seen : (traceWith e sig b l).cpu.RIP = 0x200cae) :
    ∃ t ≤ l, Applied (traceWith e sig b) j t ∧ Detailed w e sig b j i ip t (traceWith e sig b t) :=
  atResult call.covered (detailedPlan ent call nr cap domain kinds)
    (fun _ _ h => ⟨h.1.1.ready.core.priv,h.1.1.reply.pc⟩) lt (.inr seen)

end Kernel.Proofs.Direct.ProcessFiles.Listing
