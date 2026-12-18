import AgarDensity.Tables4x4x2

namespace AgarDensity

def bs44_4 : ByteArray := buildReachChunk 4

theorem reach_chunk_4 : checkReachChunk 4 bs44_4 = true := by
  native_decide

theorem score_chunk_4 : checkScoreChunk 4 bs44_4 = true := by
  native_decide

end AgarDensity
